module

public import I41.Count.Scale

@[expose] public section

/-! The case where the central height dominates the square of the
pole coefficient. Here m² is the central height and m*r the initial
denominator. The estimate allows arbitrary cancellation in m*r. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
set_option maxRecDepth 4096

namespace Run
variable {u : Run} {m r t x : ℝ}

structure Wide (u : Run) (m r : ℝ) : Prop extends u.Valid where
  mpos : 0 < m
  short : m ≤ 1/100
  rpos : 0 < r
  initial : u.z 0 = m^2
  initialD : u.D 0 = m*r
  pole : 0 ≤ u.s.d
  small : u.s.d ≤ m/100
  upper : u.s.a ≤ m^2

namespace Wide

lemma width (p : u.Wide m r) : r ≤ 2*m := by
  apply le_of_mul_le_mul_left _ p.mpos
  linarith only [p.upper,p.initial,p.initialD,p.D_zero]

lemma quadratic (p : u.Wide m r) (ht : t ∈ u.s.I) (h : t ≤ r) :
    t^2 ≤ 2*m*r := by
  linarith only [pow_le_pow_left₀ ht.1 h 2,mul_le_mul_of_nonneg_right p.width p.rpos.le]

lemma z_lower (p : u.Wide m r) (ht : t ∈ u.s.I) :
    (m^2+t^2)/100 ≤ u.z t := by
  simpa only [one_mul] using p.toValid.z_lower p.pole p.mpos p.small p.upper zero_lt_one le_rfl
    (by rw [p.initial,one_mul]) ht

lemma early_lower (p : u.Wide m r) (hx : x ∈ u.s.I) (h : x ≤ r) :
    m*r/2 ≤ u.D x := by
  let G (t : ℝ) := (1-4*t)*(m*r)-3*u.s.d*t-t^2/10000
  have hG (t : ℝ) : HasDerivAt G (-4*(m*r)-3*u.s.d-t/5000) t := by
    have H := hasDerivAt_id' t
    refine (((((H.const_mul 4).const_sub 1).mul_const (m*r)).sub
      (H.const_mul (3*u.s.d))).sub ((H.pow 2).div_const 10000)).congr_deriv ?_
    ring
  have mr := mul_pos p.mpos p.rpos
  have H : G x ≤ u.D x := by
    refine linear_barrier (k := -2) hx.1 (fun t _ => (hG t).continuousAt.continuousWithinAt)
      (p.Dcont.mono (subspan p.zero hx)) ?_ ?_
    · simp [G,p.initialD]
    · intro t ht _
      have hi := inside p.zero hx ht
      have hs := interior_subset hi
      have hr := p.D_lower_rate p.pole hs le_rfl (by rw [zero_mul];exact (p.zpos hs).le)
      refine ⟨_,_,hG t,p.D' hi,?_⟩
      unfold G
      linarith only [hr,p.pole,ht.1,mr,mul_pos ht.1 mr,
        mul_nonneg p.pole ht.1.le,sq_nonneg t]
  unfold G at H
  linarith only [H,mul_le_mul p.small h hx.1 (by have := p.mpos; positivity),
    p.quadratic hx h,mul_le_mul_of_nonneg_right (p.ok.small hx) mr.le,mr]

lemma late_ratio (p : u.Wide m r) (ht : t ∈ u.s.I) (h : r ≤ t)
    (he : (m*r+t^2)/1000 = u.D t) : t+4*u.s.d ≤ u.s.f t*(u.z t/u.D t) := by
  rw [← mul_div_assoc,le_div_iff₀ (p.Dpos ht),← he]
  have hz := p.z_lower ht
  have ht' := p.rpos.trans_le h
  have hm := p.mpos
  have H₁ := mul_le_mul (p.ok.f_bounds ht).1 hz (by positivity) (p.ok.f_nonneg ht)
  have H₂ := mul_le_mul_of_nonneg_right p.width (mul_pos hm ht').le
  have H₃ := mul_le_mul_of_nonneg_right h (sq_nonneg m)
  have H₄ := mul_le_mul_of_nonneg_right (sq_nonneg (m-t)) ht'.le
  have H₅ := mul_le_mul_of_nonneg_right p.small (show 0 ≤ m*r+t^2 by have := p.rpos; positivity)
  linarith only [H₁,H₂,H₃,H₄,H₅,mul_pos (sq_pos_of_pos hm) ht',mul_pos (sq_pos_of_pos ht') ht']

lemma lower (p : u.Wide m r) (hx : x ∈ u.s.I) :
    (m*r+x^2)/1000 ≤ u.D x := by
  have mr := mul_pos p.mpos p.rpos
  have H (t : ℝ) (ht : t ∈ u.s.I) (h : t ≤ r) : (m*r+t^2)/1000 < u.D t := by
    linarith only [p.early_lower ht h,p.quadratic ht h,mr]
  rcases le_total x r with h|h
  · exact (H x hx h).le
  have hy : r ∈ u.s.I := ⟨p.rpos.le,h.trans hx.2⟩
  let G (t : ℝ) := (m*r+t^2)/1000
  have hG (t : ℝ) : HasDerivAt G (t/500) t := by
    refine ((((hasDerivAt_id' t).pow 2).const_add (m*r)).div_const _).congr_deriv ?_
    ring
  refine contact h (fun t _ => (hG t).continuousAt.continuousWithinAt)
    (p.Dcont.mono (subspan hy hx)) (H r hy le_rfl) ?_
  intro t ht he
  have hi := inside hy hx ht
  have hs := interior_subset hi
  have ht' := p.rpos.trans ht.1
  have hratio := p.late_ratio hs ht.1.le he
  refine ⟨_,_,hG t,p.D' hi,?_⟩
  have hk := mul_le_mul_of_nonneg_right (abs_lt.mp (p.ok.k_bound _ hs)).1.le (p.Dpos hs).le
  have hf := (abs_le.mp (p.ok.forcing p.pole hs)).1
  unfold G at he
  have hm : m*r ≤ 1/100*t := by
    exact mul_le_mul p.short ht.1.le p.rpos.le (by norm_num)
  linarith only [he,hm,hk,hf,hratio,p.pole,ht',mul_le_mul_of_nonneg_right (p.ok.small hs) ht'.le]

end Wide
end Run

namespace Run.Wide
variable {u : Run} {m r x t : ℝ}

lemma z_upper_rate (p : u.Wide m r) (ht : t ∈ u.s.I) (h : t ≤ r) :
    u.s.k t*u.z t+u.s.f t*u.z t/u.D t ≤ (2+3/m)*u.z t := by
  have hp := p.early_lower ht h
  have hm := p.mpos
  have hr := p.rpos
  have hf : u.s.f t/u.D t ≤ 3/m := by
    rw [div_le_div_iff₀ (p.Dpos ht) hm]
    linarith only [hp,mul_le_mul_of_nonneg_right (p.ok.f_bounds ht).2 hm.le,
      mul_le_mul_of_nonneg_right h hm.le,mul_pos hm hr]
  rw [mul_div_right_comm]
  linarith only [mul_le_mul_of_nonneg_right hf (p.zpos ht).le,
    mul_le_mul_of_nonneg_right (abs_lt.mp (p.ok.k_bound t ht)).2.le (p.zpos ht).le]

lemma z_upper (p : u.Wide m r) (hr : r ≤ m/100) (hx : x ∈ u.s.I) (h : x ≤ r) :
    u.z x ≤ 2*m^2 := by
  let G (t : ℝ) := m^2+(6*m^2+6*m)*t
  have hG (t : ℝ) : HasDerivAt G (6*m^2+6*m) t :=
    (((hasDerivAt_id' t).const_mul _).const_add _).congr_deriv (by ring)
  have hm := p.mpos
  have hu (t : ℝ) (ht : t ∈ u.s.I) (hy : t ≤ r) : G t ≤ 2*m^2 := by
    unfold G
    linarith only [mul_le_mul_of_nonneg_left (p.ok.small ht) (sq_nonneg m),
      mul_le_mul_of_nonneg_left (hy.trans hr) hm.le,sq_nonneg m]
  refine le_trans (linear_barrier (k := 2+3/m) hx.1 (p.zcont.mono (subspan p.zero hx))
    (fun t _ => (hG t).continuousAt.continuousWithinAt) ?_ ?_) (hu _ hx h)
  · simp [G,p.initial]
  · intro t ht _
    have hi := inside p.zero hx ht
    have hs := interior_subset hi
    have hy := ht.2.le.trans h
    refine ⟨_,_,p.z' hi,hG t,?_⟩
    have he : (2+3/m)*(2*m^2) = 4*m^2+6*m := by field_simp; ring
    linarith only [p.z_upper_rate hs hy,he,sq_nonneg m,
      mul_le_mul_of_nonneg_left (hu _ hs hy) (show 0 ≤ 2+3/m by positivity)]

lemma D_upper (p : u.Wide m r) (hr : r ≤ m/100) (hx : x ∈ u.s.I) (h : x ≤ r) :
    u.D x ≤ 9*m*r := by
  let G (t : ℝ) := m*r+8*m*t
  have hG (t : ℝ) : HasDerivAt G (8*m) t :=
    (((hasDerivAt_id' t).const_mul _).const_add _).congr_deriv (by ring)
  have hm := p.mpos
  have hu (t : ℝ) (hy : t ≤ r) : G t ≤ 9*m*r := by
    unfold G
    linarith only [mul_le_mul_of_nonneg_left hy hm.le]
  refine le_trans (linear_barrier (k := 2) hx.1 (p.Dcont.mono (subspan p.zero hx))
    (fun t _ => (hG t).continuousAt.continuousWithinAt) ?_ ?_) (hu _ h)
  · simp [G,p.initialD]
  · intro t ht _
    have hi := inside p.zero hx ht
    have hs := interior_subset hi
    have hy := ht.2.le.trans h
    refine ⟨_,_,p.D' hi,hG t,?_⟩
    have hf : u.s.f t*(u.z t/u.D t) ≤ 5*m := by
      rw [← mul_div_assoc,div_le_iff₀ (p.Dpos hs)]
      have h₁ := mul_le_mul (p.ok.f_bounds hs).2 (p.z_upper hr hs hy) (p.zpos hs).le
        (show 0 ≤ 101/100*t by have := ht.1; positivity)
      linarith only [h₁,mul_le_mul_of_nonneg_right hy (sq_nonneg m),
        mul_le_mul_of_nonneg_left (p.early_lower hs hy) hm.le,mul_pos (sq_pos_of_pos hm) p.rpos]
    have hk := mul_le_mul_of_nonneg_right (abs_lt.mp (p.ok.k_bound _ hs)).2.le (p.Dpos hs).le
    have hF := (abs_le.mp (p.ok.forcing p.pole hs)).2
    linarith only [hk,hF,hf,p.small,hu _ hy,hy,hr,hm,
      mul_le_mul_of_nonneg_left (show r ≤ 1/10000 by linarith only [hr,p.short]) hm.le]

end Run.Wide

end I41.Count
