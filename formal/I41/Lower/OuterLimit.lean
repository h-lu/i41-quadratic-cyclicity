module

public import I41.Lower.Phase

@[expose] public section

/-! The limiting equation and its primitive on the compact line. -/
noncomputable section
open Set Filter Topology Real Function MeasureTheory
namespace I41.Lower

namespace Line

lemma A_deriv {t : ℝ} (ht : t ∈ openI) :
    HasDerivAt A (-2*X t * X' t * A t^2) t := by
  have hd := ((X_deriv ht).pow 2).const_add 1
  have hn : 1+X t^2 ≠ 0 := by positivity
  have hh := (hasDerivAt_const t (1:ℝ)).div hd hn
  rw [A_eq ht]
  apply HasDerivAt.congr_of_eventuallyEq (hh.congr_deriv ?_)
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with v hv
    exact A_eq hv
  · simp only [Pi.pow_apply]
    field_simp
    ring

end Line
namespace Plan
open Line

def full (d : Plan) (b t : ℝ) :=
  4*(d.p*C t^2+d.q₃*C t*Line.B t+d.q₂*Line.B t^2) +
    (b-4*d.p)*d.G₀ t^2*exp (d.phase t)
def primitive (d : Plan) (t : ℝ) := 3*log (d.G₀ t) + d.phase t
def transfer (d : Plan) (b : ℝ) := 4*d.p+(b-4*d.p)*exp d.logGain

variable (d : Plan) {t : ℝ}

lemma full_cont (hc : 1 < d.c) (b : ℝ) : Continuous (d.full b) := by
  have h₁ := smooth_B.continuous
  have h₂ := smooth_C.continuous
  have h₃ := d.continuous_G₀
  have h₄ := d.phase_cont hc
  unfold full
  fun_prop

lemma primitive_cont (hc : 1 < d.c) : Continuous d.primitive :=
  (continuous_const.mul (d.continuous_G₀.log fun t => (d.G₀_pos hc t).ne')).add (d.phase_cont hc)

@[simp] lemma full_left (b : ℝ) : d.full b (-1) = b := by
  obtain ⟨ha,hb,hc,_⟩ := edge (t := -1) (Or.inl rfl)
  simp [full,G₀,ha,hb,hc]

lemma full_right (hc : 1 < d.c) (b : ℝ) : d.full b 1 = d.transfer b := by
  obtain ⟨ha,hb,hc',_⟩ := edge (t := 1) (Or.inr rfl)
  simp [full,G₀,ha,hb,hc',d.phase_right hc,transfer]

@[simp] lemma primitive_left : d.primitive (-1) = 0 := by
  obtain ⟨ha,hb,_,_⟩ := edge (t := -1) (Or.inl rfl)
  simp [primitive,G₀,ha,hb]

lemma primitive_right (hc : 1 < d.c) : d.primitive 1 = d.logGain := by
  obtain ⟨ha,hb,_,_⟩ := edge (t := 1) (Or.inr rfl)
  simp [primitive,G₀,ha,hb,d.phase_right hc]

lemma f_deriv (x : ℝ) : HasDerivAt d.f (2*x+2) x := by
  have h := hasDerivAt_id' x
  apply (((h.pow 2).add (h.const_mul 2)).add_const d.c).congr_deriv
  ring

lemma M_zero (ht : t ∈ openI) (y : ℝ) :
    d.M 0 t 0 y = X t * (1-d.G₀ t) := by
  simp [M,Q,rad,K,j,G₀,B_eq ht,C_eq ht]
  ring

lemma G₀_deriv (ht : t ∈ openI) :
    HasDerivAt d.G₀ ((2+2*X t*(1-d.G₀ t))*w t) t := by
  have hd := (Line.A_deriv ht).mul ((d.f_deriv _).comp t (X_deriv ht))
  apply HasDerivAt.congr_of_eventuallyEq (hd.congr_deriv ?_)
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with v hv
    exact d.G₀_eq hv
  · rw [d.G₀_eq ht,w_eq ht]
    simp only [comp_apply]
    ring

lemma pace_zero (t y : ℝ) : d.pace 0 t 0 y = 2*w t / d.G₀ t := by
  rw [pace,d.G_zero]
  norm_num [Q,rad,K,mul_comm]

lemma primitive_deriv (hc : 1 < d.c) (ht : t ∈ openI) (y : ℝ) :
    HasDerivAt d.primitive (d.toll 0 t 0 y) t := by
  apply ((((d.G₀_deriv ht).log (d.G₀_pos hc t).ne').const_mul 3).add
    (d.phase_deriv hc t)).congr_deriv
  rw [toll,d.pace_zero,correction,d.M_zero ht,phaseRate]
  simp only [K,zero_pow (by norm_num : 2 ≠ 0),mul_zero,add_zero,zero_mul,zero_div]
  ring

lemma V_zero (ht : t ∈ openI) (y : ℝ) : d.V 0 t 0 y =
    2*(X t*(1-d.G₀ t))*y + 4*Line.A t^2*d.forcing 0 (X t) ((X t^2-d.c)/2) := by
  have he : d.Yz 0 t 0 y = Line.A t * (X t^2-d.c) := by
    simp [Yz,Z,Q,rad,K,B,A_eq ht]
    field_simp
    ring
  rw [V,d.M_zero ht,he,B_eq ht,C_eq ht,forcing]
  simp [Q,rad,K]
  ring

def liftSolution (d : Plan) (b t : ℝ) :=
  d.A (X t) + ((b-4*d.p)/4) * (d.f (X t))^2 * exp (d.phase t)

lemma lift_eq (ht : t ∈ openI) (b : ℝ) :
    d.full b t = 4*Line.A t^2*d.liftSolution b t := by
  rw [full,liftSolution,d.G₀_eq ht,B_eq ht,C_eq ht,A]
  ring

lemma lift_deriv (hc : 1 < d.c) (ht : t ∈ openI) (b : ℝ) :
    HasDerivAt (d.liftSolution b)
      (X' t*(2*X t*d.liftSolution b t+d.forcing 0 (X t) ((X t^2-d.c)/2))*2/d.f (X t)) t := by
  have hA := (d.A_deriv _).comp t (X_deriv ht)
  have hf := (d.f_deriv _).comp t (X_deriv ht)
  apply (hA.add (((hf.pow 2).const_mul ((b-4*d.p)/4)).mul (d.phase_deriv hc t).exp)).congr_deriv
  simp only [comp_apply,Pi.pow_apply]
  rw [← d.particular,liftSolution,phaseRate,w_eq ht,d.G₀_eq ht]
  have hp := A_pos ht
  have hn := d.f_pos hc (X t)
  field_simp
  ring

lemma full_deriv (hc : 1 < d.c) (ht : t ∈ openI) (b : ℝ) :
    HasDerivAt (d.full b) (d.drive 0 t 0 (d.full b t)) t := by
  have hd := (((Line.A_deriv ht).pow 2).const_mul 4).mul (d.lift_deriv hc ht b)
  apply HasDerivAt.congr_of_eventuallyEq (hd.congr_deriv ?_)
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with v hv
    exact d.lift_eq hv _
  · simp only [Pi.pow_apply]
    rw [drive,d.pace_zero,d.V_zero ht,d.lift_eq ht,d.G₀_eq ht,w_eq ht]
    have hp := A_pos ht
    have hn := d.f_pos hc (X t)
    field_simp
    ring

end Plan
end I41.Lower
