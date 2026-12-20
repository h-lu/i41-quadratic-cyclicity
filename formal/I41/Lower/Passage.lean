module

public import I41.Lower.Profile

@[expose] public section

/-! Actual central half-passages and their limits for moving initial data. -/
noncomputable section
open Set Filter Topology Real Function
open scoped NNReal
namespace I41.Lower

lemma lip_affine {f : RHS} {B : ℝ → ℝ} {p : ℝ → ℝ} (hB : ContinuousOn B T)
    (hp : LipschitzWith 1 p)
    (hf : ∀ t ∈ T, ∀ x y, f t x - f t y = B t * (p x - p y)) :
    ∃ C, ∀ t ∈ T, LipschitzWith C (f t) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  refine ⟨M.toNNReal,fun t ht => lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_⟩
  have hl : dist (p x) (p y) ≤ dist x y := by simpa using hp.dist_le_mul x y
  rw [dist_eq_norm,hf t ht,norm_mul]
  exact mul_le_mul ((hM t ht).trans (Real.le_coe_toNNReal _))
    (by rwa [dist_eq_norm] at hl) (norm_nonneg _) (by positivity)

lemma RegularSol.constant_tracks {f : RHS} {a : ℝ} {u : ℝ → ℝ} (hu : RegularSol f a u)
    {α : Type*} {l : Filter α} {x : α → ℝ} (hx : Tendsto x l (𝓝 a)) :
    Tracks l (fun _ => f) x u := by
  apply tracking_regular hu hx
  intro t ht
  have hn : ∀ᶠ q in 𝓝 (t,u t), Nice f q := ContDiffAt.eventually (hu.nice t ht) (by simp)
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds] with q hq
  have hs : Tendsto (Prod.snd : α × Plane → Plane) (l ×ˢ 𝓝[T ×ˢ univ] q) (𝓝 q) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  exact ⟨hs.eventually (ContDiffAt.eventually hq (by simp)),
    (ContDiffAt.continuousAt hq).tendsto.comp hs⟩

namespace Plan

variable {d : Plan} {s k b ρ t : ℝ} {α : Type*} {l : Filter α} {r B₀ : α → ℝ}

lemma limit_cont (d : Plan) {k : ℝ} (hk : 0 < k) (s : ℝ) :
    Continuous (uncurry (d.limitEq k s)) := by
  have h₁ := (d.guard_smooth k).continuous
  have h₂ := (d.guard'_smooth k).continuous
  unfold uncurry limitEq innerLimit
  fun_prop (disch := intro _; exact (d.guard_pos hk _).ne')

lemma limit_lip (d : Plan) {k : ℝ} (hk : 0 < k) (s : ℝ) :
    ∃ C, ∀ t ∈ T, LipschitzWith C (d.limitEq k s t) := by
  have h₁ := (d.guard_smooth k).continuous
  have h₂ := (d.guard'_smooth k).continuous
  have hc : Continuous (fun t => -s*d.guard' k (s*t)/d.guard k (s*t)) := by
    fun_prop (disch := intro _; exact (d.guard_pos hk _).ne')
  have hp : LipschitzWith 1 (fun x : ℝ => max x 0) := by
    simpa using LipschitzWith.id.max (LipschitzWith.const (0:ℝ))
  apply lip_affine hc.continuousOn hp
  intro t _ x y
  unfold limitEq innerLimit
  ring

lemma central_nice (d : Plan) {s ρ k t y : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (h : 0 < d.D ρ (s*t) (d.eta k ρ (s*t) y)) :
    Nice (d.centralEq k s ρ) (t,y) := by
  have hg : ContDiff ℝ 1 (fun p : Plane => (s*p.1,p.2)) := by fun_prop
  exact (contDiffAt_const (c := s)).mul
    (ContDiffAt.comp (f := fun p : Plane => (s*p.1,p.2)) (t,y)
      (d.nice_innerRhs hk hρ h) hg.contDiffAt)

lemma central_compatible (d : Plan) {s k t y : ℝ} (hk : 0 < k)
    (hr : Tendsto r l (𝓝[>] 0)) (h : k ≤ d.P (s*t) ∨ 0 < y) :
    Compatible l (fun i => d.centralEq k s (r i)) (d.limitEq k s) (t,y) := by
  let m := l ×ˢ 𝓝[T ×ˢ (univ : Set ℝ)] (t,y)
  have hρ : Tendsto (fun w : α × Plane => r w.1) m (𝓝[>] 0) := hr.comp tendsto_fst
  have hq : Tendsto (Prod.snd : α × Plane → Plane) m (𝓝 (t,y)) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hx := hq.fst_nhds.const_mul s
  have hy := hq.snd_nhds
  have hd := (d.limit_den hρ hx hy h).eventually_const_lt (d.guard_pos hk _)
  refine ⟨?_,(d.limit_innerRhs hk hρ hx hy h).const_mul s⟩
  filter_upwards [hd,(tendsto_nhdsWithin_iff.mp hρ).2] with w hw hp
  exact d.central_nice hk hp ((d.den_pos_iff hp _ _ _).mp hw)

lemma Leg.arm_tracks (h : d.Leg k s b) (hr : Tendsto r l (𝓝[>] 0))
    (hb : Tendsto B₀ l (𝓝 b)) :
    Tracks l (fun i => d.centralEq k s (r i)) (fun i => d.core (B₀ i) 0) (d.profile k s b) := by
  have hx : Tendsto (fun i => d.core (B₀ i) 0) l (𝓝 (d.core b 0)) :=
    ((((action_deriv h.he h.at_b.1).continuousAt.tendsto.comp hb).const_sub _).div_const _)
  obtain ⟨C,hC⟩ := d.limit_lip h.hk s
  refine tracking_global h.profile_sol hC (d.limit_cont h.hk s).continuousOn hx ?_
  intro t ht
  have hq : Tendsto (fun p : Plane => p) (𝓝[T ×ˢ (univ : Set ℝ)] (t,d.profile k s b t))
      (𝓝 (t,d.profile k s b t)) := tendsto_id.mono_left nhdsWithin_le_nhds
  rcases h.safe ht with h₁|h₂
  · have hf := (d.P_deriv (s*t)).continuousAt.tendsto.comp (hq.fst_nhds.const_mul s)
    filter_upwards [hf.eventually_const_lt h₁] with q hq
    exact d.central_compatible h.hk hr (.inl hq.le)
  · filter_upwards [hq.snd_nhds.eventually_const_lt h₂] with q hq
    exact d.central_compatible h.hk hr (.inr hq)

structure Transit (d : Plan) (k s ρ b : ℝ) : Prop where
  regular : RegularSol (d.centralEq k s ρ) (d.core b 0) (d.arm k s ρ b)
  pos : ∀ t ∈ T, 0 < d.D ρ (s*t) (d.armHeight k s ρ b t)

lemma Leg.arm_limit (h : d.Leg k s b) (hr : Tendsto r l (𝓝[>] 0))
    (hb : Tendsto B₀ l (𝓝 b)) {v : α → ℝ} (hv : Tendsto v l (𝓝[T] t)) (ht : t ∈ T) :
    Tendsto (fun i => d.arm k s (r i) (B₀ i) (v i)) l (𝓝 (d.profile k s b t)) :=
  (h.arm_tracks hr hb).moving h.profile_sol.cont tendsto_id hv ht

lemma Leg.transit (h : d.Leg k s b) (hr : Tendsto r l (𝓝[>] 0))
    (hb : Tendsto B₀ l (𝓝 b)) :
    ∀ᶠ i in l, d.Transit k s (r i) (B₀ i) := by
  have hp : ∀ᶠ i in l, ∀ t ∈ T, 0 < d.D (r i) (s*t) (d.armHeight k s (r i) (B₀ i) t) := by
    refine compact_uniform isCompact_Icc fun t ht => ?_
    have hρ := hr.comp (tendsto_fst (g := 𝓝[T] t))
    have hy := h.arm_limit hρ (hb.comp tendsto_fst) tendsto_snd ht
    have hx := (tendsto_snd (f := l) (g := 𝓝[T] t)).mono_right nhdsWithin_le_nhds
    have hd := d.limit_den hρ (hx.const_mul s) hy ((h.safe ht).imp_left LT.lt.le)
    filter_upwards [hd.eventually_const_lt (d.guard_pos h.hk _),
      (tendsto_nhdsWithin_iff.mp hρ).2] with p hp hr
    exact (d.den_pos_iff hr _ _ _).mp hp
  filter_upwards [(h.arm_tracks hr hb).regular,hp] with i hi hj
  exact ⟨hi,hj⟩

lemma Leg.height_end (h : d.Leg k s b) (hr : Tendsto r l (𝓝[>] 0))
    (hb : Tendsto B₀ l (𝓝 b)) :
    Tendsto (fun i => d.armHeight k s (r i) (B₀ i) 1) l (𝓝 ((s^2-b^2)/2)) := by
  have ht := d.eta_limit k hr (tendsto_const_nhds (x := s*1)) ((h.arm_tracks hr hb).at_time one_T)
  rw [h.profile_end] at ht
  exact ht

end Plan
end I41.Lower
