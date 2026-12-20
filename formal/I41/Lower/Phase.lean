module

public import I41.Lower.OuterChart

@[expose] public section

/-! Exact logarithmic contraction of the outer limiting equation. -/
noncomputable section
open Set Filter Topology Real Function MeasureTheory
namespace I41.Lower.Plan
open Line

def G₀ (d : Plan) (t : ℝ) := 1+2*Line.B t+(d.c-1)*Line.A t
def phaseRate (d : Plan) (t : ℝ) := -4*w t / d.G₀ t
def phase (d : Plan) (t : ℝ) := ∫ u in (-1:ℝ)..t, d.phaseRate u
def angle (d : Plan) (t : ℝ) :=
  -4 * arctan ((X t+1)/√(d.c-1)) / √(d.c-1)
def logGain (d : Plan) := -4 * π / √(d.c-1)

variable (d : Plan) {t : ℝ}

lemma G₀_pos (hc : 1 < d.c) (t : ℝ) : 0 < d.G₀ t := by
  have hh := H_pos t
  have he : d.G₀ t * H t = (t+Line.a t^2)^2 + (d.c-1)*Line.a t^4 := by
    unfold G₀ Line.B Line.A
    field_simp
    unfold H
    ring
  apply pos_of_mul_pos_left _ hh.le
  rw [he]
  by_cases ha : Line.a t = 0
  · have ht : t^2 = 1 := by unfold Line.a at ha; linarith
    simp [ha,ht]
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sub_pos.mpr hc)
      (pow_pos (abs_pos.mpr ha) 4 |>.trans_eq (Even.pow_abs (by decide : Even 4) _)))

lemma G₀_eq (ht : t ∈ openI) : d.G₀ t = Line.A t * d.f (X t) := by
  rw [G₀,B_eq ht,A_eq ht,f]
  field_simp
  ring

lemma G_zero (t y : ℝ) : d.G 0 t 0 y = d.G₀ t := by
  have h : Line.A t + C t = 1 := by
    unfold Line.A C
    rw [← add_div]
    exact div_self (H_pos t).ne'
  simp [G,G₀,Yz,Z,Q,rad,K,B]
  linarith

lemma continuous_G₀ : Continuous d.G₀ := by
  have h₁ := smooth_A.continuous
  have h₂ := smooth_B.continuous
  unfold G₀
  fun_prop

lemma continuous_phaseRate (hc : 1 < d.c) : Continuous d.phaseRate :=
  (continuous_const.mul smooth_w.continuous).div d.continuous_G₀ fun t => (d.G₀_pos hc t).ne'

lemma phase_deriv (hc : 1 < d.c) (t : ℝ) : HasDerivAt d.phase (d.phaseRate t) t := by
  have hh := d.continuous_phaseRate hc
  exact intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable (-1) t)
    hh.stronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt

lemma phase_cont (hc : 1 < d.c) : Continuous d.phase :=
  continuous_iff_continuousAt.mpr fun t => (d.phase_deriv hc t).continuousAt

lemma angle_deriv (hc : 1 < d.c) (ht : t ∈ openI) :
    HasDerivAt d.angle (d.phaseRate t) t := by
  have hp : 0 < √(d.c-1) := sqrt_pos.mpr (sub_pos.mpr hc)
  have hA := A_pos ht
  have hf := d.f_pos hc (X t)
  apply (((((X_deriv ht).add_const 1).div_const (√(d.c-1))).arctan).const_mul
    (-4)).div_const (√(d.c-1)) |>.congr_deriv
  rw [phaseRate,w_eq ht,d.G₀_eq ht]
  have hs := sq_sqrt (sub_pos.mpr hc).le
  field_simp
  unfold f
  rw [hs]
  ring

lemma angle_left (hc : 1 < d.c) :
    Tendsto d.angle (𝓝[>] (-1)) (𝓝 (-4 * (-(π/2)) / √(d.c-1))) := by
  have he : Tendsto (fun t => X t+1) (𝓝[>] (-1)) atBot := by
    apply tendsto_atBot.mpr
    intro b
    filter_upwards [X_bot.eventually (eventually_le_atBot (b-1))] with t ht
    linarith
  have hd := he.atBot_div_const (sqrt_pos.mpr (sub_pos.mpr hc))
  have h := (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hd
  exact (h.const_mul _).div_const _

lemma angle_right (hc : 1 < d.c) :
    Tendsto d.angle (𝓝[<] 1) (𝓝 (-4 * (π/2) / √(d.c-1))) := by
  have he : Tendsto (fun t => X t+1) (𝓝[<] 1) atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [X_top.eventually (eventually_ge_atTop (b-1))] with t ht
    linarith
  have hd := he.atTop_div_const (sqrt_pos.mpr (sub_pos.mpr hc))
  have h := (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hd
  exact (h.const_mul _).div_const _

@[simp] lemma phase_left : d.phase (-1) = 0 := intervalIntegral.integral_same
lemma phase_right (hc : 1 < d.c) : d.phase 1 = d.logGain := by
  unfold phase
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num : (-1:ℝ) < 1)
    (fun _ ht => d.angle_deriv hc ht) ((d.continuous_phaseRate hc).intervalIntegrable _ _)
    (d.angle_left hc) (d.angle_right hc)]
  unfold logGain
  ring

end I41.Lower.Plan
