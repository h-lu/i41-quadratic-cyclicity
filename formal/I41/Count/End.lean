module

public import I41.Count.Tail

@[expose] public section

/-! Control of the additive endpoint corrections in the second variation. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
set_option maxRecDepth 4096
namespace Run

def response (u : Run) (l c : ℝ) := u.second+c*u.gain^2-l*u.gain*u.first

namespace Hit
variable {u : Run} {m y x t ρ C l c : ℝ}

lemma last_tail (p : u.Hit m y x) : u.s.T ∈ Icc x u.s.T := right_mem_Icc.mpr p.at_hit.2

lemma K_tail (p : u.Hit m y x) (ht : t ∈ Icc x u.s.T) :
    |u.K t| ≤ 60*(y+u.J t) := by
  have hs := p.tail ht
  linarith only [p.K_abs hs (p.late_ratio ht).2,p.late_U ht,
    p.small_b,p.ypos,p.Jpos _ hs]

lemma J₁_tail (p : u.Hit m y x) (ht : t ∈ Icc x u.s.T) :
    |u.J₁ t| ≤ 61*((y+u.J t)*u.J t) := by
  have hj := p.Jpos _ (p.tail ht)
  rw [J₁,abs_mul,abs_of_pos hj]
  have h₁ := abs_add_le (u.K t) (u.J t)
  rw [abs_of_pos hj] at h₁
  have h₂ : |u.K t+u.J t| ≤ 61*(y+u.J t) := by linarith only [h₁,p.K_tail ht,p.ypos]
  linarith only [mul_le_mul_of_nonneg_left h₂ hj.le]

lemma K₁_tail (p : u.Hit m y x) (ht : t ∈ Icc x u.s.T) :
    |u.K₁ t-u.B t| ≤ 250*((y+u.J t)*u.J t) := by
  have hs := p.tail ht
  have hj := p.Jpos _ hs
  have hd := p.Dpos hs
  have hz := p.zpos hs
  have h₁ : |1+u.s.b-u.z t/u.D t| ≤ 4 := by
    have ha := abs_le.mp p.ok.short_b
    have hr := p.late_ratio ht
    apply abs_le.mpr
    constructor <;> linarith only [ha.1,ha.2,hr.1,hr.2]
  have h₂ : |u.s.A t/u.D t| ≤ 1 := by
    have he : u.s.A t/u.D t = 1-u.z t/u.D t := by
      field_simp
      unfold D Arm.den
      ring
    rw [he]
    have hr := p.late_ratio ht
    apply abs_le.mpr
    constructor <;> linarith only [hr.1,hr.2]
  have he : u.K₁ t-u.B t = -(u.J₁ t*(1+u.s.b-u.z t/u.D t)+
      ((u.z t/u.D t)*(u.s.A t/u.D t))*u.J t^2) := by unfold K₁;ring
  rw [he,abs_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (div_pos hz hd),abs_of_nonneg (sq_nonneg (u.J t))]
  have H₁ := mul_le_mul (p.J₁_tail ht) h₁ (abs_nonneg _) ((abs_nonneg _).trans (p.J₁_tail ht))
  have H₂ := mul_le_mul (p.late_ratio ht).2 h₂ (abs_nonneg _) (by norm_num)
  linarith only [H₁,mul_le_mul_of_nonneg_right H₂ (sq_nonneg (u.J t)),mul_pos p.ypos hj,sq_nonneg (u.J t)]

lemma end_error (p : u.Hit m y x) (h : u.Pinned ρ)
    (hl : |l| ≤ |C|) (hc : |c| ≤ |C|) :
    |u.response l c-u.B u.s.T| ≤ 300*cost ρ C*((y+u.J u.s.T)*u.J u.s.T) := by
  have hj := p.Jpos _ p.last
  have hz := p.zpos p.last
  have h₁ : |u.gain| ≤ u.J u.s.T := by
    rw [gain,abs_of_pos (mul_pos hz hj)]
    simpa only [one_mul,terminal] using mul_le_mul_of_nonneg_right h.height.2 hj.le
  have h₂ := mul_le_mul hc (pow_le_pow_left₀ (abs_nonneg _) h₁ 2) (sq_nonneg _) (abs_nonneg C)
  have h₃ := mul_le_mul (mul_le_mul hl h₁ (abs_nonneg _) (abs_nonneg C))
    (p.K_tail p.last_tail) (abs_nonneg _) (mul_nonneg (abs_nonneg C) hj.le)
  have he : u.response l c-u.B u.s.T = (u.K₁ u.s.T-u.B u.s.T)+c*u.gain^2-l*u.gain*u.K u.s.T := by
    unfold response first second;ring
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul,abs_pow,abs_mul,abs_mul]
  have hu : 1+|C| ≤ cost ρ C := by
    unfold cost;linarith only [show 0 < 1/ρ from one_div_pos.mpr h.pos]
  have hy := p.ypos
  linarith only [h₂,h₃,p.K₁_tail p.last_tail,
    mul_le_mul_of_nonneg_right hu (mul_pos (add_pos hy hj) hj).le,
    mul_nonneg (abs_nonneg C) (mul_pos hy hj).le,
    mul_nonneg (abs_nonneg C) (sq_nonneg (u.J u.s.T)),mul_pos hy hj,sq_nonneg (u.J u.s.T)]

end Hit
end Run

namespace Run.Hit
variable {u : Run} {m y x ρ C l c : ℝ}

lemma end_sign (p : u.Hit m y x) (h : u.Pinned ρ) (hl : |l| ≤ |C|) (hc : |c| ≤ |C|)
    (hy : cost ρ C*y ≤ 1/10^30*u.s.T^2) :
    0 < u.s.e*u.response l c := by
  have hx := p.pos
  have ht := p.ok.pos
  have hj := p.Jpos _ p.last
  have hv := p.Jpos _ p.at_hit
  have hp := p.ypos
  have hw := Arm.L_pos p.pole hx
  have hC : 0 ≤ cost ρ C := by linarith only [cost_large h.pos C]
  have h₁ := p.late_J p.last_tail
  have h₂ : u.s.T*(y+u.J u.s.T) ≤ 2*y := by
    linarith only [h₁,p.upper,mul_le_mul_of_nonneg_left (p.J_le p.at_hit) hx.le,
      mul_le_mul_of_nonneg_right (p.ok.small p.last) hp.le,hp]
  have h₃ : u.s.T*u.J u.s.T ≤ u.s.L x*u.J x := by
    refine h₁.trans (mul_le_mul_of_nonneg_right ?_ hv.le)
    exact le_add_of_nonneg_left (div_nonneg p.pole hx.le)
  have h₄ := mul_le_mul h₂ h₃ (mul_pos ht hj).le (show 0 ≤ 2*y by positivity)
  have H : |u.s.e*(u.response l c-u.B u.s.T)| ≤ 1/10^23*(u.s.L x*u.J x) := by
    rw [abs_mul,p.ok.abs_e,one_mul]
    refine (p.end_error h hl hc).trans ?_
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
    linarith only [mul_le_mul_of_nonneg_left h₄ hC,
      mul_le_mul_of_nonneg_right hy (mul_pos hw hv).le,
      mul_pos (sq_pos_of_pos ht) (mul_pos hw hv)]
  linarith only [(abs_le.mp H).1,p.late_B p.last_tail,mul_pos hw hv]

end Run.Hit

end I41.Count
