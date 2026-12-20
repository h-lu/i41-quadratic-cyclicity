module

public import I41.Lower.Passage

@[expose] public section

/-! Corrected divergence over a central half-passage. The two sides of
the transition have different limits, which are handled before integration. -/
noncomputable section
open Set Filter Topology Real Function MeasureTheory
namespace I41.Lower

variable {α : Type*} {l : Filter α}

/-- Compactness upgrades joint convergence to a single eventual bound. -/
lemma compact_bound {F : α → ℝ → ℝ} {f : ℝ → ℝ} (hc : ContinuousOn f T)
    (h : ∀ t ∈ T, Tendsto (fun q : α × ℝ => F q.1 q.2) (l ×ˢ 𝓝[T] t) (𝓝 (f t))) :
    ∃ C, ∀ᶠ i in l, ∀ t ∈ T, ‖F i t‖ ≤ C := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨M+1,compact_uniform isCompact_Icc fun t ht => ?_⟩
  have hm := lt_of_le_of_lt (hM t ht) (lt_add_one M)
  exact ((h t ht).norm.eventually_lt_const hm).mono fun _ hi => hi.le

lemma unit_dominated [l.IsCountablyGenerated] {F : α → ℝ → ℝ} {f : ℝ → ℝ} {C : ℝ}
    (hc : ∀ᶠ i in l, ContinuousOn (F i) T)
    (hb : ∀ᶠ i in l, ∀ t ∈ T, ‖F i t‖ ≤ C)
    (hl : ∀ᵐ t : ℝ, t ∈ T → Tendsto (fun i => F i t) l (𝓝 (f t))) :
    Tendsto (fun i => ∫ t in (0:ℝ)..1, F i t) l (𝓝 (∫ t in (0:ℝ)..1, f t)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [hc] with i hi
    rw [uIoc_of_le zero_le_one]
    exact (hi.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [hb] with i hi
    rw [uIoc_of_le zero_le_one]
    exact Eventually.of_forall fun t ht => hi t (Ioc_subset_Icc_self ht)
  · rw [uIoc_of_le zero_le_one]
    exact hl.mono fun _ h ht => h (Ioc_subset_Icc_self ht)

namespace Plan
variable {d : Plan} {k s b ρ t : ℝ} {r B₀ : α → ℝ}

def armDensity (d : Plan) (k s ρ b t : ℝ) :=
  s*d.innerCost ρ (s*t) (d.armHeight k s ρ b t)
def armIntegral (d : Plan) (k s ρ b : ℝ) :=
  ∫ t in (0:ℝ)..1, d.armDensity k s ρ b t

lemma Transit.height_continuous (h : d.Transit k s ρ b) (hρ : 0 < ρ) :
    ContinuousOn (d.armHeight k s ρ b) T := by
  have hx : ContinuousOn (fun t : ℝ => s*t) T := by fun_prop
  have hh : ContinuousOn (fun t => (s*t,d.arm k s ρ b t)) T :=
    hx.prodMk h.regular.cont
  unfold armHeight
  simpa only [uncurry,comp_def] using (d.smooth_eta k hρ).continuous.comp_continuousOn hh

lemma Transit.den_continuous (h : d.Transit k s ρ b) (hρ : 0 < ρ) :
    ContinuousOn (fun t => d.D ρ (s*t) (d.armHeight k s ρ b t)) T := by
  have hx : ContinuousOn (fun t : ℝ => s*t) T := by fun_prop
  simpa only [uncurry,comp_def] using (d.smooth_D ρ).continuous.comp_continuousOn
    (hx.prodMk (h.height_continuous hρ))

lemma Transit.density_continuous (h : d.Transit k s ρ b) (hρ : 0 < ρ) :
    ContinuousOn (d.armDensity k s ρ b) T := by
  have hx : ContinuousOn (fun t : ℝ => s*t) T := by fun_prop
  have he : ContinuousOn (fun t => d.E ρ (s*t) (d.armHeight k s ρ b t)) T := by
    simpa only [uncurry,comp_def] using (d.smooth_E ρ).continuous.comp_continuousOn
      (hx.prodMk (h.height_continuous hρ))
  have hd := h.den_continuous hρ
  unfold armDensity innerCost
  fun_prop (disch := exact fun t ht => (h.pos t ht).ne')

namespace Leg
lemma bound_density (h : d.Leg k s b) (hr : Tendsto r l (𝓝[>] 0)) (hb : Tendsto B₀ l (𝓝 b)) :
    ∃ M, ∀ᶠ i in l, ∀ t ∈ T, ‖d.armDensity k s (r i) (B₀ i) t‖ ≤ M := by
  let f := fun t => (d.P' (s*t)-d.guard k (s*t)*max (d.profile k s b t) 0)/d.guard k (s*t)
  let F := fun i t => d.costFactor k (r i) (s*t) (d.arm k s (r i) (B₀ i) t)
  have hc : ContinuousOn f T := by
    have hu := h.profile_sol.cont
    have hg := (d.guard_smooth k).continuous
    unfold f P'
    fun_prop (disch := intros; exact (d.guard_pos h.hk _).ne')
  have hl : ∀ t ∈ T, Tendsto (fun q : α × ℝ => F q.1 q.2) (l ×ˢ 𝓝[T] t) (𝓝 (f t)) := by
    intro t ht
    have hρ := hr.comp (tendsto_fst (g := 𝓝[T] t))
    have hy := h.arm_limit hρ (hb.comp tendsto_fst) tendsto_snd ht
    have hx := (tendsto_snd (f := l) (g := 𝓝[T] t)).mono_right nhdsWithin_le_nhds
    exact d.limit_costFactor h.hk hρ (hx.const_mul s) hy ((h.safe ht).imp_left LT.lt.le)
  obtain ⟨C,hC⟩ := compact_bound hc hl
  refine ⟨‖s‖*C,?_⟩
  filter_upwards [hC,(tendsto_nhdsWithin_iff.mp hr).2] with i hi hρ t ht
  unfold armDensity armHeight
  rw [d.innerCost_eq hρ,norm_mul,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
  have hw := weight_range hρ (d.arm k s (r i) (B₀ i) t)
  exact (mul_le_of_le_one_left (norm_nonneg _) (by rw [Real.norm_eq_abs,abs_of_nonneg hw.1]
                                                   exact hw.2)).trans (hi t ht)

lemma log_integral (h : d.Leg k s b) :
    (∫ t in (0:ℝ)..1, {t | t ≤ b/s}.indicator (fun t => s * (d.P' (s*t) / d.P (s*t))) t) =
      log (d.P b) - log (d.P 0) := by
  have ht := h.hit.1.le
  rw [intervalIntegral.integral_indicator (Ioo_subset_Icc_self h.hit)]
  have hp : ∀ t ∈ Icc 0 (b/s), d.P (s*t) ≠ 0 :=
    fun t ht => (h.hk.trans (h.good t ht).2).ne'
  have hc : ContinuousOn (fun t => s * (d.P' (s*t) / d.P (s*t))) (Icc 0 (b/s)) := by
    have h₁ : Continuous d.P := continuous_iff_continuousAt.mpr fun x => (d.P_deriv x).continuousAt
    unfold P'
    fun_prop (disch := exact hp)
  have hd : ∀ t ∈ uIcc 0 (b/s), HasDerivAt (fun u => log (d.P (s*u))) (s*(d.P' (s*t)/d.P (s*t))) t := by
    rw [uIcc_of_le ht]
    intro t hmem
    apply (((d.P_deriv _).comp t ((hasDerivAt_id' t).const_mul s)).log (hp t hmem)).congr_deriv
    simp only [comp_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc ht),
    h.eq_b,mul_zero]

lemma integral_limit [l.IsCountablyGenerated] (h : d.Leg k s b) (hr : Tendsto r l (𝓝[>] 0))
    (hb : Tendsto B₀ l (𝓝 b)) :
    Tendsto (fun i => d.armIntegral k s (r i) (B₀ i)) l
      (𝓝 (log (d.P b)-log (d.P 0))) := by
  rw [← h.log_integral]
  obtain ⟨M,hM⟩ := h.bound_density hr hb
  refine unit_dominated (F := fun i => d.armDensity k s (r i) (B₀ i)) ?_ hM ?_
  · filter_upwards [h.transit hr hb,(tendsto_nhdsWithin_iff.mp hr).2] with i hi hρ
    exact hi.density_continuous hρ
  · have hn : ∀ᵐ t : ℝ, t ≠ b/s := by simp [ae_iff]
    filter_upwards [hn] with t ht ht'
    have hy := h.arm_limit hr hb (tendsto_const_nhdsWithin ht') ht'
    rcases lt_or_gt_of_ne ht with he|he
    · rw [indicator_of_mem (show t ∈ {v | v ≤ b/s} from he.le)]
      rw [h.early he.le] at hy
      exact (d.limit_innerCost_neg h.hk hr tendsto_const_nhds hy
        (h.good t ⟨ht'.1,he.le⟩).2.le (h.core_neg ⟨ht'.1,he⟩)).const_mul s
    · rw [indicator_of_notMem (show t ∉ {v | v ≤ b/s} from he.not_ge)]
      rw [h.late he.le] at hy
      have hf := (d.limit_innerCost_pos h.hk hr (tendsto_const_nhds (x := s*t)) hy
        (h.tail_pos he)).const_mul s
      rw [mul_zero] at hf
      exact hf

end Leg
end Plan
end I41.Lower
