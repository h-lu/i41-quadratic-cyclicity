module

public import I41.Count.Regime

@[expose] public section

/-! Derivatives and coefficient estimates away from the common centre. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
set_option maxRecDepth 4096

namespace Arm
variable {s : Arm} {t : ℝ}

lemma L_pos (hd : 0 ≤ s.d) (ht : 0 < t) : 0 < s.L t :=
  add_pos_of_nonneg_of_pos (div_nonneg hd ht.le) ht

lemma L_diff (s : Arm) (ht : 0 < t) : HasDerivAt s.L (1-s.d/t^2) t := by
  have h := hasDerivAt_id' t
  refine (((hasDerivAt_const t s.d).div h ht.ne').add h).congr_deriv ?_
  ring

lemma L_factor (s : Arm) (ht : 0 < t) : s.L t*t = s.d+t^2 := by
  unfold L; field_simp

namespace Ok

lemma l_diff (p : s.Ok) (h : t ∈ s.I) (ht : 0 < t) : HasDerivAt s.l (s.l₁ t) t := by
  have H := hasDerivAt_id' t
  refine ((((hasDerivAt_const t (-s.d)).div H ht.ne').add (H.mul (p.c_deriv _ h))).const_mul s.e).congr_deriv ?_
  unfold l₁; ring

lemma l₁_diff (p : s.Ok) (h : t ∈ s.I) (ht : 0 < t) : HasDerivAt s.l₁ (s.l₂ t) t := by
  have H := hasDerivAt_id' t
  refine (((((hasDerivAt_const t s.d).div (H.pow 2) (sq_pos_of_pos ht).ne').add (p.c_deriv _ h)).add
    (H.mul (p.c₁_deriv _ h))).const_mul s.e).congr_deriv ?_
  simp only [l₂,Pi.pow_apply]; field_simp;ring

lemma H_diff (p : s.Ok) (h : t ∈ s.I) (ht : 0 < t) : HasDerivAt s.H (s.H₁ t) t := by
  have hf : HasDerivAt s.f (s.w t+t*s.w₁ t) t :=
    ((hasDerivAt_id' t).mul (p.w_deriv _ h)).congr_deriv (by ring)
  exact (p.l₁_diff h ht).div hf (p.f_pos h ht).ne'

lemma l_bound (p : s.Ok) (hd : 0 ≤ s.d) (h : t ∈ s.I) (ht : 0 < t) :
    |s.l t| ≤ 4*s.L t := by
  rw [l,abs_mul,p.abs_e,one_mul,neg_div]
  have hu := div_nonneg hd ht.le
  unfold L
  apply abs_le.mpr
  constructor <;> linarith only [hu,ht,mul_le_mul_of_nonneg_left (p.c_bound _ h).1.le ht.le,
    mul_le_mul_of_nonneg_left (p.c_bound _ h).2.le ht.le]

lemma l₁_scale (p : s.Ok) (hd : 0 ≤ s.d) (h : t ∈ s.I) (ht : 0 < t) :
    s.L t ≤ s.e*s.l₁ t*t ∧ s.e*s.l₁ t*t ≤ 4*s.L t := by
  rw [l₁,← mul_assoc,← sq,p.e_sq,one_mul]
  have he : s.d/t^2*t = s.d/t := by field_simp
  have hc := abs_lt.mp (p.c₁_bound t h)
  have H : 1 ≤ s.c t+t*s.c₁ t ∧ s.c t+t*s.c₁ t ≤ 4 := by
    constructor <;> nlinarith only [hc.1,hc.2,ht,p.small h,(p.c_bound t h).1,(p.c_bound t h).2]
  unfold L
  constructor <;> linarith only [he,mul_le_mul_of_nonneg_right H.1 ht.le,
    mul_le_mul_of_nonneg_right H.2 ht.le,div_nonneg hd ht.le]

lemma l₁_bound (p : s.Ok) (hd : 0 ≤ s.d) (h : t ∈ s.I) (ht : 0 < t) :
    |s.l₁ t| *t ≤ 4*s.L t := by
  have H := p.l₁_scale hd h ht
  have he := abs_of_pos ((L_pos hd ht).trans_le H.1)
  rw [abs_mul,abs_mul,p.abs_e,one_mul,abs_of_pos ht] at he
  exact he.le.trans H.2

lemma l₂_bound (p : s.Ok) (hd : 0 ≤ s.d) (h : t ∈ s.I) (ht : 0 < t) :
    |s.l₂ t| *t^2 ≤ 2*s.L t := by
  have H : |2*s.c₁ t+t*s.c₂ t| ≤ 30 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos ht,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [p.c₁_bound t h,mul_le_mul_of_nonneg_left (p.c₂_bound t h).le ht.le,p.small h]
  rw [l₂,abs_mul,p.abs_e,one_mul,add_assoc,← abs_of_nonneg (sq_nonneg t),← abs_mul,
    add_mul,show -2*s.d/t^3*t^2 = -(2*(s.d/t)) by field_simp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (div_nonneg hd ht.le)),
    abs_mul,abs_of_nonneg (sq_nonneg t),L]
  linarith only [mul_le_mul_of_nonneg_right H (sq_nonneg t),
    mul_le_mul_of_nonneg_right (p.small h) ht.le,ht]

end Ok
end Arm

namespace Arm.Ok
variable {s : Arm} {t : ℝ}

lemma H_scale (p : s.Ok) (hd : 0 ≤ s.d) (h : t ∈ s.I) (ht : 0 < t) :
    s.L t/2 ≤ s.e*s.H t*t^2 ∧ s.e*s.H t*t^2 ≤ 10*s.L t := by
  have H := p.l₁_scale hd h ht
  have hw := p.w_pos h
  have he : s.e*s.H t*t^2 = s.e*s.l₁ t*t/s.w t := by
    unfold Arm.H Arm.f;field_simp
  rw [he,le_div_iff₀ hw,div_le_iff₀ hw]
  have hl := Arm.L_pos hd ht
  constructor <;> linarith only [H.1,H.2,hl,
    mul_le_mul_of_nonneg_left (p.w_bound _ h).1.le hl.le,
    mul_le_mul_of_nonneg_left (p.w_bound _ h).2.le hl.le]

lemma H_bound (p : s.Ok) (hd : 0 ≤ s.d) (h : t ∈ s.I) (ht : 0 < t) :
    |s.H t| *t^2 ≤ 10*s.L t := by
  have H := p.H_scale hd h ht
  have he := abs_of_pos ((half_pos (Arm.L_pos hd ht)).trans_le H.1)
  rw [abs_mul,abs_mul,p.abs_e,one_mul,abs_of_nonneg (sq_nonneg t)] at he
  exact he.le.trans H.2

lemma H₁_bound (p : s.Ok) (hd : 0 ≤ s.d) (h : t ∈ s.I) (ht : 0 < t) :
    |s.H₁ t| *t^3 ≤ 100*s.L t := by
  have hw := p.w_pos h
  have hl := Arm.L_pos hd ht
  have hw₁ : |s.w t+t*s.w₁ t| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos ht,abs_of_pos hw]
    linarith only [mul_le_mul_of_nonneg_left (p.w₁_bound t h).le ht.le,
      p.small h,(p.w_bound t h).2]
  have he : s.H₁ t*t^3 = (s.l₂ t-s.H t*(s.w t+t*s.w₁ t))*t^2/s.w t := by
    unfold Arm.H₁ Arm.H Arm.f; field_simp
  rw [← abs_of_pos (pow_pos ht 3),← abs_mul,he,abs_div,abs_of_pos hw,div_le_iff₀ hw,
    abs_mul,abs_of_nonneg (sq_nonneg t)]
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (sq_nonneg t)).trans ?_
  rw [abs_mul]
  linarith only [p.l₂_bound hd h ht,p.H_bound hd h ht,hl,
    mul_le_mul_of_nonneg_left hw₁ (mul_nonneg (abs_nonneg (s.H t)) (sq_nonneg t)),
    mul_le_mul_of_nonneg_left (p.w_bound _ h).1.le hl.le]

lemma H_total (p : s.Ok) (hd : 0 ≤ s.d) (h : t ∈ s.I) (ht : 0 < t) :
    |s.H₁ t+s.k t*s.H t| *t^3 ≤ 200*s.L t := by
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg ht.le 3)).trans ?_
  rw [abs_mul]
  have hl := Arm.L_pos hd ht
  have hk := mul_le_mul (p.k_bound t h).le (p.H_bound hd h ht)
    (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (by norm_num)
  linarith only [p.H₁_bound hd h ht,hl,
    mul_le_mul hk (p.small h) ht.le (show 0 ≤ 2*(10*s.L t) by positivity)]

end Arm.Ok

end I41.Count
