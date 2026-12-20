module

public import I41.Count.Loss

@[expose] public section

/-! Two-sided bounds on the regular part of the denominator. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
set_option maxRecDepth 4096

namespace Arm
variable (s : Arm) (q x : ℝ)

def envelope := q*s.e*s.a+(4*|s.a|+(1/10-q)*s.d)*x+|s.b| *x^2+(3/4+5/4*q)*x^3
def envelope₁ := 4*|s.a|+(1/10-q)*s.d+2*|s.b| *x+(9/4+15/4*q)*x^2

lemma envelope_deriv : HasDerivAt (s.envelope q) (s.envelope₁ q x) x := by
  have h := hasDerivAt_id' x
  refine ((((h.const_mul (4*|s.a|+(1/10-q)*s.d)).const_add (q*s.e*s.a)).add
    ((h.pow 2).const_mul |s.b|)).add ((h.pow 3).const_mul (3/4+5/4*q))).congr_deriv ?_
  simp only [envelope₁]
  ring

namespace Ok
variable {s : Arm} {q x : ℝ}

lemma wc (p : s.Ok) (hx : x ∈ s.I) : 2 ≤ s.w x*s.c x ∧ s.w x*s.c x ≤ 4 := by
  obtain ⟨hw,hw'⟩ := p.w_bound _ hx
  obtain ⟨hc,hc'⟩ := p.c_bound _ hx
  constructor <;> nlinarith

lemma envelope_small (p : s.Ok) (hd : 0 ≤ s.d) (hx : x ∈ s.I) (hq : q=1 ∨ q = -1) :
    |s.envelope q x| ≤ 2*|s.a|+s.d/100+|s.b| *x/10+x^2/10 := by
  have he : |q*s.e*s.a| = |s.a| := by
    rw [abs_mul,abs_mul,p.abs_e]
    rcases hq with rfl|rfl <;> simp
  have ha := abs_le.mp he.le
  have ht := p.small hx
  have hn := hx.1
  have h₁ := mul_le_mul_of_nonneg_left ht (abs_nonneg s.a)
  have h₂ := mul_le_mul_of_nonneg_left ht hd
  have h₃ := mul_le_mul_of_nonneg_left ht (mul_nonneg (abs_nonneg s.b) hn)
  have h₄ := mul_le_mul_of_nonneg_left ht (sq_nonneg x)
  have h₅ := mul_nonneg hd hn
  have h₆ := mul_nonneg (abs_nonneg s.b) hn
  have h₇ := mul_nonneg (sq_nonneg x) hn
  unfold envelope
  apply abs_le.mpr
  rcases hq with rfl|rfl <;> constructor <;>
    linarith only [ha.1,ha.2,h₁,h₂,h₃,h₄,h₅,h₆,h₇,abs_nonneg s.a,hd,sq_nonneg x,
      mul_nonneg (abs_nonneg s.a) hn,mul_nonneg (abs_nonneg s.b) (sq_nonneg x)]

lemma envelope_super (p : s.Ok) (hd : 0 ≤ s.d) (hx : x ∈ s.I) (hq : q=1 ∨ q = -1) :
    s.k x*s.envelope q x+q*s.e*(s.f x*s.b+s.j x) ≤ s.envelope₁ q x := by
  have hk : s.k x*s.envelope q x ≤ 2*(2*|s.a|+s.d/100+|s.b| *x/10+x^2/10) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (p.k_bound _ hx).le (p.envelope_small hd hx hq) (abs_nonneg _) (by norm_num)
  have hb : q*s.e*(s.f x*s.b) ≤ 101/100*x*|s.b| := by
    have hq' : |q| = 1 := by rcases hq with rfl|rfl <;> norm_num
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,hq',p.abs_e,one_mul,one_mul,abs_mul,abs_of_nonneg (p.f_nonneg hx)]
    exact mul_le_mul_of_nonneg_right (p.f_bounds hx).2 (abs_nonneg _)
  have hj : q*s.e*s.j x = q*s.w x*(-s.d+x^2*s.c x) := by
    unfold j
    linear_combination q*s.w x*(-s.d+x^2*s.c x)*p.e_sq
  rw [mul_add,hj,envelope₁]
  obtain ⟨hc,hc'⟩ := p.wc hx
  obtain ⟨hw,hw'⟩ := p.w_bound _ hx
  rcases hq with rfl|rfl <;> linarith only [hk,hb,mul_nonneg (abs_nonneg s.b) hx.1,
    mul_le_mul_of_nonneg_right hc (sq_nonneg x),mul_le_mul_of_nonneg_right hc' (sq_nonneg x),
    mul_le_mul_of_nonneg_right hw.le hd,mul_le_mul_of_nonneg_right hw'.le hd,hd,sq_nonneg x]

lemma envelope_bound (p : s.Ok) (hd : 0 ≤ s.d) (hx : x ∈ s.I) (hq : q=1 ∨ q = -1) :
    q*s.e*s.A x ≤ s.envelope q x := by
  have hs := subspan p.zero hx
  refine linear_barrier (k := 2) hx.1 ((continuousOn_const.mul p.A_cont).mono hs)
    (fun t _ => (envelope_deriv s q t).continuousAt.continuousWithinAt) ?_ ?_
  · simp [envelope,p.start]
  · intro t ht hy
    have h := hs (Ioo_subset_Icc_self ht)
    refine ⟨_,_,(p.A_deriv t h).const_mul (q*s.e),envelope_deriv s q t,?_⟩
    simp only [Pi.mul_apply] at hy ⊢
    have hk := (le_abs_self _).trans (p.k_bound t h).le
    linarith only [p.envelope_super hd h hq,mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hy.le)]

end Ok
end Arm

namespace Arm.Ok
variable {s : Arm} {x m w : ℝ}

lemma directed (p : s.Ok) (hd : 0 ≤ s.d) (hx : x ∈ s.I) :
    s.e*s.a-(4*|s.a|+11/10*s.d)*x-|s.b| *x^2+x^3/2 ≤ s.e*s.A x ∧
    s.e*s.A x ≤ s.e*s.a+(4*|s.a|-9/10*s.d)*x+|s.b| *x^2+2*x^3 := by
  have h₁ := p.envelope_bound hd hx (Or.inr rfl)
  have h₂ := p.envelope_bound hd hx (Or.inl rfl)
  unfold envelope at h₁ h₂
  constructor <;> linarith only [h₁,h₂]

lemma difference (p : s.Ok) (hd : 0 ≤ s.d) (hx : x ∈ s.I) :
    |s.A x-s.a| ≤ (4*|s.a|+2*s.d)*x+|s.b| *x^2+2*x^3 := by
  have he := p.directed hd hx
  have hn := mul_nonneg hd hx.1
  have ht := mul_nonneg (sq_nonneg x) hx.1
  apply abs_le.mpr
  rcases p.sign with h|h <;> rw [h] at he <;> constructor <;>
    linarith only [he.1,he.2,hn,ht]

lemma difference_simple (p : s.Ok) (hd : 0 ≤ s.d) (hx : x ∈ s.I) :
    |s.A x-s.a| ≤ |s.a|/10000+2*s.d*x+x^2/10000 := by
  refine (p.difference hd hx).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (p.small hx) (abs_nonneg s.a),
    mul_le_mul_of_nonneg_right p.short_b (sq_nonneg x),
    mul_le_mul_of_nonneg_left (p.small hx) (sq_nonneg x),abs_nonneg s.a,sq_nonneg x]

lemma A_abs (p : s.Ok) (hd : 0 ≤ s.d) (hx : x ∈ s.I) :
    |s.A x| ≤ 2*|s.a|+2*s.d*x+|s.b| *x^2+2*x^3 := by
  have hs := abs_le.mp (p.difference hd hx)
  have ha := abs_le.mp (le_refl |s.a|)
  apply abs_le.mpr
  constructor <;> linarith only [hs.1,hs.2,ha.1,ha.2,abs_nonneg s.a,
    mul_le_mul_of_nonneg_left (p.small hx) (abs_nonneg s.a)]

lemma j_abs (p : s.Ok) (hd : 0 ≤ s.d) (hx : x ∈ s.I) :
    |s.j x| ≤ 2*s.d+4*x^2 := by
  rw [j,abs_mul,abs_mul,p.abs_e,one_mul,abs_of_pos (p.w_pos hx)]
  have hc : 0 < s.c x := by linarith [(p.c_bound _ hx).1]
  have h := mul_le_mul_of_nonneg_left (abs_add_le (-s.d) (x^2*s.c x)) (p.w_pos hx).le
  rw [abs_neg,abs_of_nonneg hd,abs_of_nonneg (mul_nonneg (sq_nonneg x) hc.le)] at h
  linarith only [h,mul_le_mul_of_nonneg_right (p.w_bound _ hx).2.le hd,
    mul_le_mul_of_nonneg_right (p.wc hx).2 (sq_nonneg x),hd]

lemma forcing (p : s.Ok) (hd : 0 ≤ s.d) (hx : x ∈ s.I) :
    |s.f x*s.b+s.j x| ≤ 2*s.d+x/10000 := by
  have h : |s.f x*s.b| ≤ 101/100*x*(1/1000000) := by
    rw [abs_mul,abs_of_nonneg (p.f_nonneg hx)]
    exact mul_le_mul (p.f_bounds hx).2 p.short_b (abs_nonneg _) (by nlinarith [hx.1])
  linarith only [h,abs_add_le (s.f x*s.b) (s.j x),p.j_abs hd hx,
    mul_le_mul_of_nonneg_right (p.small hx) hx.1,hx.1]

lemma below_scale (p : s.Ok) (hd : 0 ≤ s.d) (hx : x ∈ s.I)
    (_hm : 0 < m) (h : s.d ≤ m/100) (ha : s.a ≤ m^2) :
    s.A x ≤ 2*m^2+x^2/1000 := by
  have hD := (abs_le.mp (p.difference_simple hd hx)).2
  have h₁ : s.a+|s.a|/10000 ≤ 11/10*m^2 := by
    rcases le_total 0 s.a with hy|hy
    · rw [abs_of_nonneg hy]; nlinarith
    · rw [abs_of_nonpos hy]; nlinarith
  linarith only [hD,h₁,mul_le_mul_of_nonneg_right h hx.1,
    sq_nonneg (x-20*m),sq_nonneg x,sq_nonneg m]

lemma central (p : s.Ok) (hd : 0 ≤ s.d) (hx : x ∈ s.I)
    (h : s.d ≤ m/100) (ha : s.a = m^2) (hx' : x ≤ m) :
    m^2/2 ≤ s.A x := by
  have hD := (abs_le.mp (p.difference_simple hd hx)).1
  rw [ha,abs_of_nonneg (sq_nonneg m)] at hD
  have hm := hx.1.trans hx'
  linarith only [hD,mul_le_mul h hx' hx.1 (div_nonneg hm (by norm_num)),
    pow_le_pow_left₀ hx.1 hx' 2,sq_nonneg m]

end Arm.Ok

end I41.Count
