module

public import I41.Lower.Attainment
public import I41.Lower.Hemisphere

@[expose] public section

/-! The two central arms collapse to the marked point at infinity, while the
entire exterior trajectory converges to a parametrization of the full graphic. -/
noncomputable section
open Set Filter Topology Real Function Metric
namespace I41.Lower
open Line

def seen (p : Plane) := poincareEmbed (original p)

namespace Plan
variable {d : Plan} {k s b y t ρ : ℝ} {α : Type*} {l : Filter α}
  {r p q₁ h v : α → ℝ} {u : ℝ}

lemma inner_seen (d : Plan) {w : ℝ} (hρ : 0 < ρ) (hw : 0 < w) (x : ℝ) :
    seen (d.innerPoint ρ x w) = view d.c (ρ*x) (ρ^2*w) := by
  have he : ρ*x = x/(ρ*w)*(ρ^2*w) := by field_simp
  rw [he,view_affine (by positivity)]
  rfl

lemma outer_seen (d : Plan) (ht : t ∈ openI) (ρ y : ℝ) :
    seen (d.outerPoint ρ t y) = view d.c
      (Line.B t * Q ρ (ρ*X t) y) (Line.A t * Q ρ (ρ*X t) y) := by
  rw [B_eq ht,mul_assoc,view_affine (mul_pos (A_pos ht) (Q_pos ρ (ρ*X t) y))]
  rfl

lemma Leg.collapse (h : d.Leg k s b) (hr : Tendsto r l (𝓝[>] 0)) (hb : Tendsto p l (𝓝 b))
    (hv : Tendsto v l (𝓝[T] t)) (ht : t ∈ T) :
    Tendsto (fun i => seen (d.armPoint k s (r i) (p i) (v i))) l (𝓝 q) := by
  have hX := (hv.mono_right nhdsWithin_le_nhds).const_mul s
  have hη := d.eta_limit k hr hX (h.arm_limit hr hb hv ht)
  obtain ⟨hr₀,hp⟩ := tendsto_nhdsWithin_iff.mp hr
  have hz := view_limit (tendsto_const_nhds (x := d.c)) (hr₀.mul hX) ((hr₀.pow 2).mul hη)
  simp only [zero_pow (by norm_num : 2 ≠ 0),zero_mul,view_zero] at hz
  apply hz.congr'
  filter_upwards [hp] with i hi
  exact (d.inner_seen hi (d.eta_pos h.hk hi _ _) _).symm

lemma Leg.collapse_uniform (h : d.Leg k s b) (hr : Tendsto r l (𝓝[>] 0)) (hb : Tendsto p l (𝓝 b))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x ∈ d.armImage k s (r i) (p i), dist (seen x) q < ε := by
  have hh : ∀ᶠ i in l, ∀ t ∈ T, dist (seen (d.armPoint k s (r i) (p i) t)) q < ε := by
    refine compact_uniform isCompact_Icc fun t ht => ?_
    exact Metric.tendsto_nhds.mp (h.collapse (hr.comp tendsto_fst) (hb.comp tendsto_fst)
      tendsto_snd ht) ε hε
  filter_upwards [hh] with i hi x hx
  obtain ⟨t,ht,rfl⟩ := hx
  exact hi _ ht

lemma ray_limit (c : ℝ) {u y z : ℝ} {a b f g : α → ℝ}
    (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 u))
    (hf : Tendsto f l (𝓝 z)) (hg : Tendsto g l (𝓝 y))
    (he : z = 0 ∨ u = -1 ∨ u = 1) :
    Tendsto (fun i => view c (Line.B (b i)*Q (a i) (f i) (g i))
      (Line.A (b i)*Q (a i) (f i) (g i))) l (𝓝 (atlas c u)) := by
  have hc : Continuous (fun p : ℝ × Plane => Q p.1 p.2.1 p.2.2) := by
    unfold Q rad K
    fun_prop
  have hQ := (hc.tendsto (0,z,y)).comp (ha.prodMk_nhds (hf.prodMk_nhds hg))
  have ht := view_limit (tendsto_const_nhds (x := c))
    (((smooth_B.continuous.tendsto u).comp hb).mul hQ)
    (((smooth_A.continuous.tendsto u).comp hb).mul hQ)
  simp only [comp_def] at ht
  rcases he with rfl|he
  · have h₀ : Q 0 0 y = 2 := by norm_num [Q,rad,K]
    rw [h₀,mul_comm (Line.B u),mul_comm (Line.A u)] at ht
    exact ht
  · obtain ⟨hA,hB,_,_⟩ := edge he
    rw [hA,hB,zero_mul,view_zero] at ht
    rw [atlas_end c he]
    exact ht

lemma outer_seen_limit (d : Plan) {m : ℝ} {a : α → ℝ}
    (hr : Tendsto r l (𝓝 0)) (hp : Tendsto p l (𝓝 m)) (ha : Tendsto a l (𝓝 y))
    (hm : m ∈ closedI) (hi : ∀ᶠ i in l, p i ∈ openI)
    (hs : ∀ᶠ i in l, r i*X (p i) ∈ Icc (-3:ℝ) 3) :
    Tendsto (fun i => seen (d.outerPoint (r i) (p i) (a i))) l (𝓝 (atlas d.c m)) := by
  suffices hn : Tendsto (fun i => view d.c (Line.B (p i) * Q (r i) (r i*X (p i)) (a i))
        (Line.A (p i)*Q (r i) (r i*X (p i)) (a i))) l (𝓝 (atlas d.c m)) from
    hn.congr' (hi.mono fun i ht => (d.outer_seen ht _ _).symm)
  by_cases ht : m ∈ openI
  · have h₀ := hr.mul ((smooth_X ht).continuousAt.tendsto.comp hp)
    rw [zero_mul] at h₀
    exact ray_limit d.c hr hp h₀ ha (.inl rfl)
  have he : m = -1 ∨ m = 1 := by
    by_contra! hn
    exact ht ⟨hm.1.lt_of_ne (Ne.symm hn.1),hm.2.lt_of_ne hn.2⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hall : ∀ᶠ i in l, ∀ v ∈ Icc (-3:ℝ) 3,
      dist (view d.c (Line.B (p i)*Q (r i) v (a i)) (Line.A (p i)*Q (r i) v (a i)))
        (atlas d.c m) < ε := by
    refine compact_uniform isCompact_Icc fun v hv => ?_
    exact Metric.tendsto_nhds.mp (ray_limit d.c (hr.comp tendsto_fst) (hp.comp tendsto_fst)
      (tendsto_snd.mono_right nhdsWithin_le_nhds) (ha.comp tendsto_fst) (.inr he)) ε hε
  exact (hall.and hs).mono fun _ h => h.1 _ h.2

lemma Approach.cruise_limit (H : d.Approach l r p q₁ h u)
    (hv : Tendsto v l (𝓝[T] t)) (ht : t ∈ T) :
    Tendsto (fun i => seen (d.cruise (r i) (p i) (q₁ i) (h i) (v i))) l
      (𝓝 (sample d.c t)) := by
  have hx := mix_limit H.left H.right (hv.mono_right nhdsWithin_le_nhds)
  have hm := hv.eventually self_mem_nhdsWithin
  exact d.outer_seen_limit H.small hx (H.moving hv ht) (mix_mem ht)
    ((H.span.and hm).mono fun _ hh => hh.1.inside hh.2) (H.bound hm)

lemma Approach.cruise_uniform (H : d.Approach l r p q₁ h u) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ t ∈ T, dist (seen (d.cruise (r i) (p i) (q₁ i) (h i) t)) (sample d.c t) < ε := by
  refine compact_uniform isCompact_Icc fun t ht => ?_
  have hl := (H.comp (tendsto_fst (g := 𝓝[T] t))).cruise_limit tendsto_snd ht
  have hs := sample_limit (tendsto_const_nhds (x := d.c))
    ((tendsto_snd (f := l) (g := 𝓝[T] t)).mono_right nhdsWithin_le_nhds)
  have hd := hl.dist hs
  rw [dist_self] at hd
  exact hd.eventually_lt_const hε

def Close (S : Orbit) (c ε : ℝ) : Prop :=
  (∀ x ∈ S, ∃ t ∈ T, dist (seen x) (sample c t) < ε) ∧
  (∀ t ∈ T, ∃ x ∈ S, dist (seen x) (sample c t) < ε)

lemma Ready.both (H : d.Ready k u) (hr : Tendsto r l (𝓝[>] 0)) (hp : Tendsto p l (𝓝 u))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in l, Close (d.picture k (r i) (p i)) d.c ε := by
  filter_upwards [H.minus.collapse_uniform hr hp.neg hε,
    H.plus.collapse_uniform hr (H.partner_cont.tendsto.comp hp) hε,
    (H.approach hr hp).cruise_uniform hε] with i hm hp' hc
  constructor
  · rintro x ((hx|⟨t,ht,rfl⟩)|hx)
    · exact ⟨0,zero_T,by rw [sample_left]; exact hm _ hx⟩
    · exact ⟨t,ht,hc t ht⟩
    · exact ⟨0,zero_T,by rw [sample_left]; exact hp' _ hx⟩
  · exact fun t ht => ⟨_,Or.inl (Or.inr ⟨t,ht,rfl⟩),hc t ht⟩

end Plan
end I41.Lower
