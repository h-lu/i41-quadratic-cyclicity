module

public import I41.Circuit.Graph

@[expose] public section

/-! Order and non-blowup between two regular graphs. All cutoffs used in
the Picard constructions disappear from the resulting equations. -/
noncomputable section
open Set Filter Topology Real Function Metric
open scoped NNReal
namespace I41.Circuit
open Lower

variable {f : RHS} {a c : ℝ} {u v : ℝ → ℝ}

lemma ordered_of_lipschitz {K : ℝ → Set ℝ} {C : ℝ≥0}
    (hf : ∀ t ∈ T, LipschitzOnWith C (f t) (K t))
    (hu : Sol f a u) (hv : Sol f c v)
    (h₁ : ∀ t ∈ T, u t ∈ K t) (h₂ : ∀ t ∈ T, v t ∈ K t)
    (hac : a < c) {t : ℝ} (ht : t ∈ T) : u t < v t := by
  by_contra! hn
  have hs : Icc 0 t ⊆ T := Icc_subset_Icc_right ht.2
  obtain ⟨s,hm,he⟩ := intermediate_value_Icc' ht.1 ((hv.cont.sub hu.cont).mono hs)
    (show 0 ∈ Icc (v t-u t) (v 0-u 0) from
      ⟨sub_nonpos.mpr hn,by rw [hv.init,hu.init]; exact sub_nonneg.mpr hac.le⟩)
  have hs' : Icc 0 s ⊆ T := Icc_subset_Icc_right (hs hm).2
  have h : EqOn u v (Icc 0 s) := by
    refine ODE_solution_unique_of_mem_Icc_left (v := f) (s := K)
      (fun x hx => hf x (hs' (Ioc_subset_Icc_self hx))) (hu.cont.mono hs') ?_
      (fun x hx => h₁ x (hs' (Ioc_subset_Icc_self hx))) (hv.cont.mono hs') ?_
      (fun x hx => h₂ x (hs' (Ioc_subset_Icc_self hx))) (sub_eq_zero.mp he).symm
    · intro x hx
      have hx' := hs' (Ioc_subset_Icc_self hx)
      exact (hu.ode x hx').mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem ⟨hx.1,hx'.2⟩)
    · intro x hx
      have hx' := hs' (Ioc_subset_Icc_self hx)
      exact (hv.ode x hx').mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem ⟨hx.1,hx'.2⟩)
  exact hac.ne (hu.init.symm.trans ((h (left_mem_Icc.mpr hm.1)).trans hv.init))

lemma ordered (hu : RegularSol f a u) (hv : RegularSol f c v)
    (hac : a < c) {t : ℝ} (ht : t ∈ T) : u t < v t := by
  let K := (fun t => (t,u t)) '' T ∪ (fun t => (t,v t)) '' T
  have hk : IsCompact K := (isCompact_Icc.image_of_continuousOn
    (continuousOn_id.prodMk hu.cont)).union (isCompact_Icc.image_of_continuousOn
    (continuousOn_id.prodMk hv.cont))
  have hn : ∀ q ∈ K, Nice f q := by
    rintro _ (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · exact hu.nice t ht
    · exact hv.nice t ht
  obtain ⟨C,hC⟩ := Nice.compact_lip hk hn
  exact ordered_of_lipschitz (K := fun t => {x | (t,x) ∈ K}) (fun t _ => vertical_lip hC t)
    hu.toSol hv.toSol (fun t ht => Or.inl ⟨t,ht,rfl⟩) (fun t ht => Or.inr ⟨t,ht,rfl⟩) hac ht

variable {b : Block} {θ : Params}

lemma Graph.le (p : Graph b θ a u) (q : Graph b θ c v)
    (hac : a ≤ c) {t : ℝ} (ht : t ∈ T) : u t ≤ v t := by
  rcases hac.eq_or_lt with rfl|h
  · exact (p.regular.unique q.regular ht).le
  · exact (ordered p.regular q.regular h ht).le

lemma Good.band (g : Good b θ) {t z : ℝ} (ht : t ∈ T) (hz : dist z b.top ≤ b.top/2) :
    0 < z ∧ 0 < D θ (b.x t) z ∧ |velocity b θ t z| ≤ 16*b.δ^2 := by
  rw [Real.dist_eq,abs_le] at hz
  have h₁ : b.top/2 ≤ z := by linarith
  have h₂ : 0 < z := (half_pos b.top_pos).trans_le h₁
  have h₃ : z < 2*b.top := by linarith [b.top_pos]
  have hd := g.D_band (b.x_mem ht) h₁
  have hp := (half_pos h₂).trans hd
  have hg := (g.sign _ (b.x_mem ht) z ⟨h₂.le,h₃.le⟩).2
  refine ⟨h₂,hp,?_⟩
  rw [velocity,abs_div,abs_of_pos hp,abs_mul,abs_mul,abs_neg,
    abs_of_pos (mul_pos (by norm_num) b.δpos),abs_of_pos h₂,div_le_iff₀ hp]
  calc
    _ ≤ 2*b.δ*z*(4*b.δ) := mul_le_mul_of_nonneg_left hg.le
      (mul_nonneg (mul_nonneg (by norm_num) b.δpos.le) h₂.le)
    _ = 16*b.δ^2*(z/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd.le (by positivity)

theorem upper_graph (g : Good b θ) :
    ∃ u, Graph b θ b.top u ∧ ∀ t ∈ T, dist (u t) b.top < b.top/2 := by
  let f := velocity b θ
  let w := fun _ : ℝ => b.top
  have hd := (half_pos b.top_pos).le
  have hn : ∀ q ∈ tube w (b.top/2), Nice f q :=
    fun q hq => velocity_nice (g.band hq.1 hq.2).2.1
  obtain ⟨u,hu⟩ := cut_exists hd continuousOn_const hn b.top
  have hb : ∀ t ∈ T, ‖cut f w (b.top/2) t (u t)‖ ≤ 16*b.δ^2 := by
    intro t ht
    rw [Real.norm_eq_abs]
    exact (g.band ht (clip_mem hd b.top (u t))).2.2
  have hs : ∀ t ∈ T, dist (u t) b.top < b.top/2 := by
    intro t ht
    have hm := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      hu.ode hb zero_T ht
    rw [hu.init,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht.1] at hm
    rw [Real.dist_eq]
    refine (hm.trans ?_).trans_lt b.width
    exact mul_le_of_le_one_right (by positivity) ht.2
  refine ⟨u,⟨⟨hu.init,?_⟩,fun t ht => (g.band ht (hs t ht).le).1,
    fun t ht => (g.band ht (hs t ht).le).2.1⟩,hs⟩
  intro t ht
  exact (hu.ode t ht).congr_deriv (congrArg (f t) (clip_self (hs t ht).le))

lemma bounded_graph (g : Good b θ) (p : Graph b θ a u) (ha : a ≤ b.top) :
    ∀ t ∈ T, u t < 2*b.top := by
  obtain ⟨v,hv,hm⟩ := upper_graph g
  intro t ht
  have h := hm t ht
  rw [Real.dist_eq,abs_lt] at h
  exact (p.le hv ha ht).trans_lt (by linarith [b.top_pos])

lemma through_iff_graph (g : Good b θ) : Through b θ a ↔ a ≤ b.top ∧ Graph b θ a (path b θ a) := by
  refine ⟨fun p => ⟨p.1.2,p.graph g⟩,?_⟩
  rintro ⟨ha,p⟩
  obtain ⟨L,v,z,hp,_⟩ := p.as_passage (fun t ht => (bounded_graph g p ha t ht).le)
  exact ⟨⟨p.init ▸ p.positive 0 zero_T,ha⟩,L,v,z,hp⟩

lemma top_through (g : Good b θ) : Through b θ b.top := by
  obtain ⟨u,p,_⟩ := upper_graph g
  exact (through_iff_graph g).mpr ⟨le_rfl,p.canonical⟩



lemma Through.up (g : Good b θ) (p : Through b θ a) (hac : a ≤ c) (hc : c ≤ b.top) :
    Through b θ c := by
  rcases hac.eq_or_lt with rfl|hac
  · exact p
  rcases hc.eq_or_lt with rfl|hc
  · exact top_through g
  let u := path b θ a
  let v := path b θ b.top
  have hu : Graph b θ a u := p.graph g
  have hv : Graph b θ b.top v := (top_through g).graph g
  let m := fun t => u t+b.top
  have hm : ContinuousOn m T := hu.cont.add continuousOn_const
  let f := velocity b θ
  let F := cut f m b.top
  have hn : ∀ q ∈ tube m b.top, Nice f q := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change dist x (u t+b.top) ≤ b.top at hx
    rw [Real.dist_eq,abs_le] at hx
    exact velocity_nice ((hu.speed t ht).trans_le
      ((g.D_strict (b.x_mem ht)).monotone (show u t ≤ x by linarith)))
  obtain ⟨w,hw⟩ := cut_exists b.top_pos.le hm hn c
  obtain ⟨C,hC⟩ := Nice.compact_lip (compact_tube hm b.top) hn
  have hl : ∀ t ∈ T, LipschitzOnWith C (F t) univ := by
    intro t ht
    exact (cut_lip (u := m) b.top_pos.le
      ((vertical_lip hC t).mono (fun _ hx => ⟨ht,hx⟩))).lipschitzOnWith
  have he (t : ℝ) (ht : t ∈ T) (y : ℝ) (hy : y ∈ Icc (u t) (v t)) : F t y = f t y := by
    apply congrArg (f t)
    apply clip_self
    rw [Real.dist_eq,abs_le]
    unfold m
    constructor <;> linarith [hy.1,hy.2,hu.positive t ht,bounded_graph g hv le_rfl t ht]
  have h₁ : Sol F a u := by
    refine ⟨hu.init,fun t ht => (hu.ode t ht).congr_deriv ?_⟩
    exact (he t ht _ ⟨le_rfl,hu.le hv p.1.2 ht⟩).symm
  have h₂ : Sol F b.top v := by
    refine ⟨hv.init,fun t ht => (hv.ode t ht).congr_deriv ?_⟩
    exact (he t ht _ ⟨hu.le hv p.1.2 ht,le_rfl⟩).symm
  have h₃ (t : ℝ) (ht : t ∈ T) : w t ∈ Icc (u t) (v t) :=
    ⟨(ordered_of_lipschitz hl h₁ hw (by simp) (by simp) hac ht).le,
      (ordered_of_lipschitz hl hw h₂ (by simp) (by simp) hc ht).le⟩
  have h₄ : Graph b θ c w := by
    refine ⟨⟨hw.init,fun t ht => (hw.ode t ht).congr_deriv (he t ht _ (h₃ t ht))⟩,
      fun t ht => (hu.positive t ht).trans_le (h₃ t ht).1,fun t ht => ?_⟩
    exact (hu.speed t ht).trans_le ((g.D_strict (b.x_mem ht)).monotone (h₃ t ht).1)
  exact (through_iff_graph g).mpr ⟨hc.le,h₄.canonical⟩

lemma through_ordConnected (g : Good b θ) : OrdConnected {h | Through b θ h} :=
  ⟨fun _ ha y hc _ hy => Through.up g ha hy.1 (hy.2.trans (show Through b θ y from hc).1.2)⟩

lemma height_strict (g : Good b θ) {x : ℝ} (hx : x ∈ b.span) :
    StrictMonoOn (height b θ x) {h | Through b θ h} :=
  fun _ ha _ hc hac => ordered (Through.graph ha g).regular (Through.graph hc g).regular hac
    (b.index_mem hx)

lemma exit_strict (g : Good b θ) : StrictMonoOn (exitHeight b θ) {h | Through b θ h} :=
  fun _ ha _ hc hac => ordered (Through.graph ha g).regular (Through.graph hc g).regular hac one_T


end I41.Circuit
