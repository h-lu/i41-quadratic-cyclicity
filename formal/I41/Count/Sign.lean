module

public import I41.Count.Propagation

@[expose] public section

/-! Strict oriented sign of the second variation at first contact. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
set_option maxRecDepth 4096

namespace Run.Hit
variable {u : Run} {m y x : ℝ}

lemma J₁_hit (p : u.Hit m y x) : |u.J₁ x| ≤ 1/10^33*u.J x := by
  have h₁ := p.K_abs p.at_hit (p.z_ratio p.at_y)
  have h₂ := abs_add_le (u.K x) (u.J x)
  rw [abs_of_pos (p.Jpos _ p.at_hit)] at h₂
  rw [J₁,abs_mul,abs_of_pos (p.Jpos _ p.at_hit),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (p.Jpos _ p.at_hit).le
  linarith only [h₁,h₂,p.J_hit,p.U_bound p.at_y,p.small_b,p.small]

lemma Q_hit (p : u.Hit m y x) :
    |u.error x| ≤ 1/10^6*(u.s.L x*u.V x/x^2) := by
  refine p.error_bound.trans (le_of_eq ?_)
  have hx := p.pos
  rw [scaleQ,p.contact,level]
  field_simp

lemma H_hit (p : u.Hit m y x) :
    1/4*(u.s.L x*u.V x/x^2) ≤ u.s.e*u.s.H x*u.V x*u.F x := by
  have hx := p.pos
  have hl := Arm.L_pos p.pole hx
  have hv := p.Vpos p.at_hit
  have h₁ : u.s.L x/2/x^2 ≤ u.s.e*u.s.H x :=
    (div_le_iff₀ (sq_pos_of_pos hx)).mpr (p.ok.H_scale p.pole p.at_hit hx).1
  have h₂ := mul_le_mul h₁ p.F_hit (by norm_num)
    ((div_pos (half_pos hl) (sq_pos_of_pos hx)).le.trans h₁)
  have h₃ := mul_le_mul_of_nonneg_right h₂ hv.le
  convert h₃ using 1 <;> ring

lemma B_hit (p : u.Hit m y x) :
    1/10^21*(u.s.L x*u.J x) ≤ u.s.e*u.B x := by
  have hx := p.pos
  have hl := Arm.L_pos p.pole hx
  have hv := p.Vpos p.at_hit
  have hj := p.Jpos _ p.at_hit
  have h₁ : |u.s.e*u.error x| ≤ 1/10^6*(u.s.L x*u.V x/x^2) := by
    rw [abs_mul,p.ok.abs_e,one_mul]; exact p.Q_hit
  have h₂ : |u.s.e*u.s.l x*u.J₁ x| ≤ 4*u.s.L x*(1/10^33*u.J x) := by
    rw [abs_mul,abs_mul,p.ok.abs_e,one_mul]
    exact mul_le_mul (p.ok.l_bound p.pole p.at_hit hx) p.J₁_hit (abs_nonneg _) (by positivity)
  have h₃ : 1/10^20/2*(u.s.L x*u.J x) ≤ u.s.L x*u.V x/x^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hx),V]
    have H := p.D_hit
    unfold level at H
    linarith only [mul_le_mul_of_nonneg_right H (mul_pos hl hj).le]
  unfold error at h₁
  linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).2,h₃,p.H_hit,mul_pos hl hj]

end Run.Hit

end I41.Count
