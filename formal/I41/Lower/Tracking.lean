module

public import I41.Problem

@[expose] public section

/-!
Scalar ODEs on the closed unit interval. We select only solutions
which remain in the regular set of the given right-hand side.
The perturbed equations need no common Lipschitz bound.
-/
noncomputable section
open Set Filter Topology Metric Function
open scoped NNReal

namespace I41.Lower

abbrev T := Icc (0:ℝ) 1
lemma zero_T : (0:ℝ) ∈ T := ⟨le_rfl, zero_le_one⟩
lemma one_T : (1:ℝ) ∈ T := ⟨zero_le_one,le_rfl⟩

/-- Compactness with a free parameter filter, relative in the compact variable. -/
lemma compact_uniform {α β : Type*} [TopologicalSpace β] {l : Filter α}
    {K : Set β} (hK : IsCompact K) {Q : α → β → Prop}
    (h : ∀ x ∈ K, ∀ᶠ w in l ×ˢ 𝓝[K] x, Q w.1 w.2) :
    ∀ᶠ i in l, ∀ x ∈ K, Q i x := by
  have hs : ∀ x ∈ K, ∀ᶠ w in l ×ˢ 𝓝 x, w.2 ∈ K → Q w.1 w.2 := by
    intro x hx
    obtain ⟨a,ha,b,hb,hab⟩ := eventually_prod_iff.mp (h x hx)
    refine eventually_prod_iff.mpr ⟨a,ha,fun y => y ∈ K → b y,?_,fun {_} hi {_} hj hk => hab hi (hj hk)⟩
    exact eventually_nhdsWithin_iff.mp hb
  have hs' : ∀ᶠ w in l ×ˢ 𝓝ˢ K, w.2 ∈ K → Q w.1 w.2 := hK.mem_prod_nhdsSet_of_forall hs
  obtain ⟨a,ha,b,hb,hab⟩ := eventually_prod_iff.mp hs'
  exact ha.mono fun _ hi x hx => hab hi (show b x from mem_of_mem_nhds (nhds_le_nhdsSet hx hb)) hx

abbrev RHS := ℝ → ℝ → ℝ
def Nice (f : RHS) (q : Plane) := ContDiffAt ℝ 1 (uncurry f) q

structure Sol (f : RHS) (a : ℝ) (u : ℝ → ℝ) : Prop where
  init : u 0 = a
  ode : ∀ t ∈ T, HasDerivWithinAt u (f t (u t)) T t

structure RegularSol (f : RHS) (a : ℝ) (u : ℝ → ℝ) : Prop extends Sol f a u where
  nice : ∀ t ∈ T, Nice f (t,u t)

def solve (f : RHS) (a : ℝ) : ℝ → ℝ :=
  open Classical in if h : ∃ u, RegularSol f a u then h.choose else fun _ => 0

variable {f g : RHS} {a b : ℝ} {u v : ℝ → ℝ}

lemma Sol.cont (hu : Sol f a u) : ContinuousOn u T :=
  fun t ht => (hu.ode t ht).continuousWithinAt

lemma Sol.right (hu : Sol f a u) (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
    HasDerivWithinAt u (f t (u t)) (Ici t) t :=
  (hu.ode t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

lemma Nice.compact_lip {K : Set Plane} (hK : IsCompact K) (h : ∀ q ∈ K, Nice f q) :
    ∃ C, LipschitzOnWith C (uncurry f) K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  intro q hq
  obtain ⟨C,U,hU,hC⟩ := ContDiffAt.exists_lipschitzOnWith (h q hq)
  exact ⟨C,U,mem_nhdsWithin_of_mem_nhds hU,hC⟩

lemma vertical_lip {K : Set Plane} {C : ℝ≥0} (h : LipschitzOnWith C (uncurry f) K) (t : ℝ) :
    LipschitzOnWith C (f t) {z | (t,z) ∈ K} := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => ?_
  simpa [Prod.dist_eq] using h.dist_le_mul (t,x) hx (t,y) hy

lemma RegularSol.unique (hu : RegularSol f a u) (hv : RegularSol f a v) : EqOn u v T := by
  let K := (fun t => (t,u t)) '' T ∪ (fun t => (t,v t)) '' T
  have hk : IsCompact K := (isCompact_Icc.image_of_continuousOn
    (continuousOn_id.prodMk hu.cont)).union (isCompact_Icc.image_of_continuousOn
    (continuousOn_id.prodMk hv.cont))
  have hn : ∀ q ∈ K, Nice f q := by
    rintro _ (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · exact hu.nice t ht
    · exact hv.nice t ht
  obtain ⟨C,hC⟩ := Nice.compact_lip hk hn
  exact ODE_solution_unique_of_mem_Icc_right (s := fun t => {x | (t,x) ∈ K})
    (fun t _ => vertical_lip hC t) hu.cont hu.right
    (fun t ht => Or.inl ⟨t,Ico_subset_Icc_self ht,rfl⟩) hv.cont hv.right
    (fun t ht => Or.inr ⟨t,Ico_subset_Icc_self ht,rfl⟩) (hu.init.trans hv.init.symm)

lemma solve_spec (h : ∃ u, RegularSol f a u) : RegularSol f a (solve f a) := by
  unfold solve
  rw [dite_eq_left h]
  exact h.choose_spec

lemma RegularSol.solve_eq (hu : RegularSol f a u) : EqOn (solve f a) u T :=
  (solve_spec ⟨u,hu⟩).unique hu

def tube (u : ℝ → ℝ) (d : ℝ) : Set Plane := {q | q.1 ∈ T ∧ dist q.2 (u q.1) ≤ d}

lemma compact_tube (hc : ContinuousOn u T) (d : ℝ) : IsCompact (tube u d) := by
  have he : tube u d =
      (fun p : Plane => (p.1,u p.1+p.2)) '' (T ×ˢ Icc (-d) d) := by
    ext ⟨t,x⟩
    constructor
    · rintro ⟨ht,hd⟩
      refine ⟨(t,x-u t),⟨ht,abs_le.mp (by simpa [Real.dist_eq] using hd)⟩,?_⟩
      simp
    · rintro ⟨⟨s,y⟩,⟨hs,hy⟩,he⟩
      change (s,u s+y) = (t,x) at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨hs,by simpa [Real.dist_eq] using (abs_le.mpr hy : |y| ≤ d)⟩
  rw [he]
  apply (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
  have hm : MapsTo (Prod.fst : Plane → ℝ) (T ×ˢ Icc (-d) d) T := fun _ h => h.1
  exact continuousOn_fst.prodMk ((hc.comp continuousOn_fst hm).add continuousOn_snd)

def clip (c d x : ℝ) := max (c-d) (min x (c+d))

lemma clip_mem {d : ℝ} (hd : 0 ≤ d) (c x : ℝ) : dist (clip c d x) c ≤ d := by
  rw [Real.dist_eq,abs_le]
  unfold clip
  constructor
  · linarith [le_max_left (c-d) (min x (c+d))]
  · linarith [max_le (by linarith : c-d ≤ c+d) (min_le_right x (c+d))]

lemma clip_self {c d x : ℝ} (hx : dist x c ≤ d) : clip c d x = x := by
  rw [Real.dist_eq,abs_le] at hx
  rw [clip,min_eq_left (by linarith),max_eq_right (by linarith)]

lemma clip_lip (c d : ℝ) : LipschitzWith 1 (clip c d) := by
  unfold clip
  simpa [id_eq] using
    (LipschitzWith.const (c-d)).max (LipschitzWith.id.min (LipschitzWith.const (c+d)))


def cut (g : RHS) (u : ℝ → ℝ) (d : ℝ) (t x : ℝ) := g t (clip (u t) d x)

lemma cut_lip {C : ℝ≥0} {d : ℝ} (hd : 0 ≤ d) {t : ℝ}
    (hl : LipschitzOnWith C (g t) (closedBall (u t) d)) :
    LipschitzWith C (cut g u d t) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  apply (hl.dist_le_mul _ (clip_mem hd _ x) _ (clip_mem hd _ y)).trans
  apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
  simpa using (clip_lip (u t) d).dist_le_mul x y

lemma cut_exists {d : ℝ} (hd : 0 ≤ d) (hc : ContinuousOn u T)
    (hn : ∀ q ∈ tube u d, Nice g q) (b : ℝ) :
    ∃ v, Sol (cut g u d) b v := by
  have hk := compact_tube hc d
  obtain ⟨C,hC⟩ := Nice.compact_lip hk hn
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hC.continuousOn
  let L : ℝ≥0 := M.toNNReal
  have hmem : ∀ t ∈ T, ∀ x, (t,clip (u t) d x) ∈ tube u d :=
    fun _ ht _ => ⟨ht,clip_mem hd _ _⟩
  have hp : IsPicardLindelof (cut g u d) (⟨0,zero_T⟩ : T) b L 0 L C := by
    constructor
    · intro t ht
      have hv : LipschitzOnWith C (g t) (closedBall (u t) d) :=
        (vertical_lip hC t).mono fun _ hx => ⟨ht,hx⟩
      exact (cut_lip hd hv).lipschitzOnWith
    · intro x _
      have hp : ContinuousOn (fun t => (t,clip (u t) d x)) T := by
        unfold clip
        fun_prop
      exact hC.continuousOn.comp hp (fun t ht => hmem t ht x)
    · intro t ht x _
      exact (hM _ (hmem t ht x)).trans (Real.le_coe_toNNReal _)
    · simp
  obtain ⟨v,hv,hv'⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨v,hv,hv'⟩

lemma small_bound (C : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ T, gronwallBound δ C (0+δ) (t-0) < ε := by
  have hc : Continuous (fun δ : ℝ => gronwallBound δ C (0+δ) 1) := by
    by_cases h : (C:ℝ) = 0
    · simp only [h,gronwallBound_K0]
      fun_prop
    · simp only [gronwallBound_of_K_ne_0 h]
      fun_prop
  have h0 : gronwallBound 0 C (0+0) 1 < ε := by simpa [gronwallBound_ε0_δ0]
  have hd : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  have he : ∀ᶠ x in 𝓝 (0:ℝ), gronwallBound x C (0+x) 1 < ε := hc.continuousAt (Iio_mem_nhds h0)
  obtain ⟨δ,hδ,hb⟩ := (hd.and (he.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨δ,hδ,fun t ht => lt_of_le_of_lt ?_ hb⟩
  exact gronwallBound_mono hδ.le (by linarith) C.coe_nonneg (show t-0 ≤ 1 by simpa using ht.2)

lemma tracking_step {d : ℝ} {C : ℝ≥0} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (hu : Sol f a u)
    (hf : ∀ t ∈ T, LipschitzOnWith C (f t) (closedBall (u t) d)) :
    ∃ δ > 0, ∀ (g : RHS) (b : ℝ), dist a b < δ →
      (∀ q ∈ tube u d, Nice g q ∧ dist (f q.1 q.2) (g q.1 q.2) < δ) →
      RegularSol g b (solve g b) ∧ ∀ t ∈ T, dist (u t) (solve g b t) < ε := by
  obtain ⟨δ,hδ,hb⟩ := small_bound C (lt_min hd hε)
  refine ⟨δ,hδ,fun g b hab hg => ?_⟩
  obtain ⟨v,hv⟩ := cut_exists hd.le hu.cont (fun q hq => (hg q hq).1) b
  have hdist : ∀ t ∈ T, dist (u t) (v t) < min d ε := by
    have hL : ∀ t ∈ Ico (0:ℝ) 1, LipschitzOnWith C (cut f u d t) univ :=
      fun t ht => (cut_lip hd.le (hf t (Ico_subset_Icc_self ht))).lipschitzOnWith
    have h₁ : ∀ t ∈ Ico (0:ℝ) 1, dist (f t (u t)) (cut f u d t (u t)) ≤ 0 := by
      intros t _
      rw [cut,clip_self (by simpa using hd.le),dist_self]
    have h₂ : ∀ t ∈ Ico (0:ℝ) 1, dist (cut g u d t (v t)) (cut f u d t (v t)) ≤ δ := by
      intro t ht
      rw [dist_comm]
      exact (hg (t,clip (u t) d (v t)) ⟨Ico_subset_Icc_self ht,clip_mem hd.le _ _⟩).2.le
    have h0 : dist (u 0) (v 0) ≤ δ := by rw [hu.init,hv.init]; exact hab.le
    intro t ht
    exact (dist_le_of_approx_trajectories_ODE_of_mem (s := fun _ => univ) hL
      hu.cont hu.right h₁ (fun _ _ => trivial)
      hv.cont hv.right h₂ (fun _ _ => trivial) h0 t ht).trans_lt (hb t ht)
  have hm : ∀ t ∈ T, dist (v t) (u t) ≤ d :=
    fun t ht => by rw [dist_comm]; exact ((hdist t ht).trans_le (min_le_left _ _)).le
  have hr : RegularSol g b v := by
    refine ⟨⟨hv.init,fun t ht => ?_⟩,fun t ht => (hg (t,v t) ⟨ht,hm t ht⟩).1⟩
    simpa only [cut,clip_self (hm t ht)] using hv.ode t ht
  refine ⟨solve_spec ⟨v,hr⟩,fun t ht => ?_⟩
  rw [hr.solve_eq ht]
  exact (hdist t ht).trans_le (min_le_right _ _)



/-- Tracks a fixed solution when parameters approach a possibly singular limit.
The derivatives of the perturbed fields are not required to converge. -/
structure Tracks {α : Type*} (l : Filter α) (G : α → RHS) (b : α → ℝ) (u : ℝ → ℝ) : Prop where
  regular : ∀ᶠ i in l, RegularSol (G i) (b i) (solve (G i) (b i))
  limit : TendstoUniformlyOn (fun i => solve (G i) (b i)) u l T

variable {α : Type*} {l : Filter α} {G : α → RHS} {x : α → ℝ}

theorem tracking {d : ℝ} {C : ℝ≥0} (hd : 0 < d) (hu : Sol f a u)
    (hf : ∀ t ∈ T, LipschitzOnWith C (f t) (closedBall (u t) d)) (hx : Tendsto x l (𝓝 a))
    (hg : ∀ δ > 0, ∀ᶠ i in l, ∀ q ∈ tube u d,
      Nice (G i) q ∧ dist (f q.1 q.2) (G i q.1 q.2) < δ) :
    Tracks l G x u := by
  have step : ∀ ε > 0, ∀ᶠ i in l, RegularSol (G i) (x i) (solve (G i) (x i)) ∧
      ∀ t ∈ T, dist (u t) (solve (G i) (x i) t) < ε := by
    intro ε hε
    obtain ⟨δ,hδ,hs⟩ := tracking_step hd hε hu hf
    filter_upwards [Metric.tendsto_nhds.mp hx δ hδ,hg δ hδ] with i hi hj
    exact hs _ _ (by rwa [dist_comm]) hj
  exact ⟨(step 1 one_pos).mono fun _ h => h.1,
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε => (step ε hε).mono fun _ h => h.2⟩

lemma Tracks.at_time (h : Tracks l G x u) {t : ℝ} (ht : t ∈ T) :
    Tendsto (fun i => solve (G i) (x i) t) l (𝓝 (u t)) := h.limit.tendsto_at ht

lemma Tracks.moving (h : Tracks l G x u) (hc : ContinuousOn u T)
    {β : Type*} {m : Filter β} {p : β → α} {s : β → ℝ} {t : ℝ}
    (hp : Tendsto p m l) (hs : Tendsto s m (𝓝[T] t)) (ht : t ∈ T) :
    Tendsto (fun i => solve (G (p i)) (x (p i)) (s i)) m (𝓝 (u t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hh := Metric.tendsto_nhds.mp ((hc t ht).tendsto.comp hs) (ε/2) (half_pos hε)
  have hk := hp.eventually (Metric.tendstoUniformlyOn_iff.mp h.limit (ε/2) (half_pos hε))
  filter_upwards [hh,hk,hs.eventually self_mem_nhdsWithin] with i hi hj hm
  rw [dist_comm]
  apply (dist_triangle _ (u (s i)) _).trans_lt
  exact (add_lt_add (by rw [dist_comm]; exact hi) (hj _ hm)).trans_eq (add_halves ε)

/-- A relative open neighbourhood of a compact solution graph contains a fixed tube. -/
lemma tube_of_open {Q : Plane → Prop} (hu : ContinuousOn u T)
    (hq : ∀ t ∈ T, ∀ᶠ q in 𝓝[T ×ˢ (univ : Set ℝ)] (t,u t), Q q) :
    ∃ d > 0, ∀ q ∈ tube u d, Q q := by
  have h : ∀ᶠ y in 𝓝 (0:ℝ), ∀ t ∈ T, Q (t,u t+y) := by
    refine compact_uniform isCompact_Icc fun t ht => ?_
    have h₁ : Tendsto (Prod.fst : Plane → ℝ) (𝓝 0 ×ˢ 𝓝[T] t) (𝓝 0) := tendsto_fst
    have h₂ : Tendsto (Prod.snd : Plane → ℝ) (𝓝 0 ×ˢ 𝓝[T] t) (𝓝[T] t) := tendsto_snd
    have he := ((hu t ht).tendsto.comp h₂).add h₁
    simp only [add_zero,comp_def] at he
    have hm : Tendsto (fun q : Plane => (q.2,u q.2+q.1)) (𝓝 0 ×ˢ 𝓝[T] t)
        (𝓝[T ×ˢ (univ : Set ℝ)] (t,u t)) := by
      rw [nhdsWithin_prod_eq,nhdsWithin_univ]
      exact h₂.prodMk he
    exact hm.eventually (hq t ht)
  obtain ⟨δ,hδ,hs⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ/2,half_pos hδ,?_⟩
  rintro ⟨t,y⟩ ⟨ht,hy⟩
  have hh : dist (y-u t) 0 < δ := by
    rw [Real.dist_eq,sub_zero,← Real.dist_eq]
    exact lt_of_le_of_lt hy (half_lt_self hδ)
  simpa using hs hh t ht

lemma uniform_on_tube {d : ℝ} (hu : ContinuousOn u T)
    (hc : ContinuousOn (uncurry f) (tube u d))
    (hg : ∀ q ∈ tube u d, (∀ᶠ w in l ×ˢ 𝓝[tube u d] q, Nice (G w.1) w.2) ∧
      Tendsto (fun w : α × Plane => G w.1 w.2.1 w.2.2)
        (l ×ˢ 𝓝[tube u d] q) (𝓝 (f q.1 q.2))) :
    ∀ δ > 0, ∀ᶠ i in l, ∀ q ∈ tube u d,
      Nice (G i) q ∧ dist (f q.1 q.2) (G i q.1 q.2) < δ := by
  intro δ hδ
  refine compact_uniform (compact_tube hu d) fun q hq => ?_
  have h₁ := (hc q hq).tendsto.comp (tendsto_snd (f := l))
  have h₂ := h₁.dist (hg q hq).2
  rw [uncurry_apply_pair,dist_self] at h₂
  exact (hg q hq).1.and (h₂.eventually (Iio_mem_nhds hδ))



/-- A local form of coefficient convergence convenient for parameterized equations. -/
def Compatible (l : Filter α) (G : α → RHS) (f : RHS) (q : Plane) : Prop :=
  (∀ᶠ w in l ×ˢ 𝓝[T ×ˢ (univ : Set ℝ)] q, Nice (G w.1) w.2) ∧
    Tendsto (fun w : α × Plane => G w.1 w.2.1 w.2.2)
      (l ×ˢ 𝓝[T ×ˢ (univ : Set ℝ)] q) (𝓝 (f q.1 q.2))

lemma Compatible.restrict (h : Compatible l G f (t,y)) {d : ℝ} {u : ℝ → ℝ} :
    (∀ᶠ w in l ×ˢ 𝓝[tube u d] (t,y), Nice (G w.1) w.2) ∧
    Tendsto (fun w : α × Plane => G w.1 w.2.1 w.2.2)
      (l ×ˢ 𝓝[tube u d] (t,y)) (𝓝 (f t y)) := by
  have hs : tube u d ⊆ T ×ˢ (univ : Set ℝ) := fun _ hq => ⟨hq.1,trivial⟩
  have hle := Filter.prod_mono (le_refl l) (nhdsWithin_mono (t,y) hs)
  exact ⟨h.1.filter_mono hle,h.2.mono_left hle⟩

theorem tracking_global {C : ℝ≥0} (hu : Sol f a u)
    (hf : ∀ t ∈ T, LipschitzWith C (f t))
    (hc : ContinuousOn (uncurry f) (T ×ˢ (univ : Set ℝ)))
    (hx : Tendsto x l (𝓝 a))
    (hg : ∀ t ∈ T, ∀ᶠ q in 𝓝[T ×ˢ (univ : Set ℝ)] (t,u t), Compatible l G f q) :
    Tracks l G x u := by
  obtain ⟨d,hd,hq⟩ := tube_of_open hu.cont hg
  apply tracking hd hu (fun t ht => (hf t ht).lipschitzOnWith) hx
  refine uniform_on_tube hu.cont (hc.mono fun _ h => ⟨h.1,trivial⟩) ?_
  rintro ⟨t,y⟩ hm
  exact (hq _ hm).restrict

theorem tracking_regular (hu : RegularSol f a u) (hx : Tendsto x l (𝓝 a))
    (hg : ∀ t ∈ T, ∀ᶠ q in 𝓝[T ×ˢ (univ : Set ℝ)] (t,u t), Compatible l G f q) :
    Tracks l G x u := by
  have hn : ∀ t ∈ T, ∀ᶠ q in 𝓝[T ×ˢ (univ : Set ℝ)] (t,u t), Nice f q := by
    intro t ht
    exact (ContDiffAt.eventually (hu.nice t ht) (by simp)).filter_mono nhdsWithin_le_nhds
  obtain ⟨d,hd,hq⟩ := tube_of_open hu.cont (fun t ht => (hn t ht).and (hg t ht))
  obtain ⟨C,hC⟩ := Nice.compact_lip (compact_tube hu.cont d) (fun q h => (hq q h).1)
  have hf : ∀ t ∈ T, LipschitzOnWith C (f t) (closedBall (u t) d) :=
    fun t ht => (vertical_lip hC t).mono fun _ hm => ⟨ht,hm⟩
  apply tracking hd hu.toSol hf hx
  refine uniform_on_tube hu.cont hC.continuousOn ?_
  rintro ⟨t,y⟩ hm
  exact (hq _ hm).2.restrict


end I41.Lower
