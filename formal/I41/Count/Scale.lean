module

public import I41.Count.Shape

@[expose] public section

/-! Flight estimates at one fixed central scale m. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
set_option maxRecDepth 4096

namespace Run.Valid
variable {u : Run} {m w t x : ℝ}

lemma z_lower_rate (p : u.Valid) (ht : t ∈ u.s.I) (hw : 0 ≤ w)
    (h : w*u.D t ≤ u.z t) :
    -2*u.z t+99/100*t*w ≤ u.s.k t*u.z t+u.s.f t*u.z t/u.D t := by
  have hz := (le_div_iff₀ (p.Dpos ht)).mpr h
  have hf := mul_le_mul (p.ok.f_bounds ht).1 hz hw (p.ok.f_nonneg ht)
  rw [← mul_div_assoc] at hf
  linarith only [hf,mul_le_mul_of_nonneg_right (abs_lt.mp (p.ok.k_bound t ht)).1.le (p.zpos ht).le]

lemma D_lower_rate (p : u.Valid) (hd : 0 ≤ u.s.d) (ht : t ∈ u.s.I) (hw : 0 ≤ w)
    (h : w*u.D t ≤ u.z t) :
    -2*u.D t + 99/100*t*w - (2*u.s.d+t/10000) ≤
      u.s.k t*u.D t+u.s.f t*(u.z t/u.D t+u.s.b)+u.s.j t := by
  have hz := (le_div_iff₀ (p.Dpos ht)).mpr h
  have hf := mul_le_mul (p.ok.f_bounds ht).1 hz hw (p.ok.f_nonneg ht)
  linarith only [hf,mul_le_mul_of_nonneg_right (abs_lt.mp (p.ok.k_bound t ht)).1.le (p.Dpos ht).le,
    (abs_le.mp (p.ok.forcing hd ht)).1]

lemma z_lower (p : u.Valid) (hd : 0 ≤ u.s.d) (hm : 0 < m)
    (h : u.s.d ≤ m/100) (ha : u.s.a ≤ m^2)
    (hw : 0 < w) (hw' : w ≤ 1) (hz : w*m^2 ≤ u.z 0)
    (hx : x ∈ u.s.I) :
    w*(m^2+x^2)/100 ≤ u.z x := by
  let G (t : ℝ) := w*((1/2-4*t)*m^2+t^2/100)
  have hG (t : ℝ) : HasDerivAt G (w*(-4*m^2+t/50)) t := by
    have H := hasDerivAt_id' t
    refine (((((H.const_mul 4).const_sub (1/2)).mul_const (m^2)).add
      ((H.pow 2).div_const 100)).const_mul w).congr_deriv ?_
    ring
  have hlow (t : ℝ) (ht : t ∈ u.s.I) : w*(m^2+t^2)/100 ≤ G t := by
    unfold G
    linarith only [mul_le_mul_of_nonneg_left (p.ok.small ht) (mul_pos hw (sq_pos_of_pos hm)).le,
      mul_pos hw (sq_pos_of_pos hm)]
  refine (hlow x hx).trans (contact hx.1 (fun t _ => (hG t).continuousAt.continuousWithinAt)
    (p.zcont.mono (subspan p.zero hx)) ?_ ?_)
  · unfold G
    linarith only [hz,mul_pos hw (sq_pos_of_pos hm)]
  · intro t ht he
    have hi := inside p.zero hx ht
    have hs : t ∈ u.s.I := interior_subset hi
    have hl : w/10*u.D t ≤ u.z t := by
      rw [D,Arm.den]
      have hu := p.ok.below_scale hd hs hm h ha
      have hp := mul_le_mul_of_nonneg_left hu hw.le
      have hz' := mul_le_mul_of_nonneg_right hw' (p.zpos hs).le
      unfold G at he
      linarith only [he,hp,hz',mul_le_mul_of_nonneg_left (p.ok.small hs)
        (mul_pos hw (sq_pos_of_pos hm)).le,mul_pos hw (sq_pos_of_pos hm),
        mul_nonneg hw.le (sq_nonneg t)]
    refine ⟨_,_,hG t,p.z' hi,lt_of_lt_of_le ?_ (p.z_lower_rate hs (by positivity) hl)⟩
    unfold G at he
    linarith only [he,mul_pos hw (sq_pos_of_pos hm),mul_pos hw ht.1,
      mul_nonneg (mul_pos hw ht.1).le (sq_nonneg m),
      mul_le_mul_of_nonneg_left (p.ok.small hs) (mul_pos hw ht.1).le]

lemma D_lower (p : u.Valid) (hd : 0 ≤ u.s.d) (hm : 0 < m)
    (h : u.s.d ≤ m/100) (ha : u.s.a = m^2)
    (hw : 0 < w) (hw' : w ≤ 1) (hz : w*m^2 ≤ u.z 0)
    (hx : x ∈ u.s.I) :
    w/200*(m^2+x^2) ≤ u.D x := by
  let G (t : ℝ) := w/200*(m^2+t^2)
  have hc (t : ℝ) (ht : t ∈ u.s.I) (h' : t ≤ m) : G t < u.D t := by
    unfold G D Arm.den
    have H := mul_le_mul_of_nonneg_right hw' (add_nonneg (sq_nonneg m) (sq_nonneg t))
    linarith only [H,pow_le_pow_left₀ ht.1 h' 2,p.zpos ht,p.ok.central hd ht h ha h',sq_nonneg m]
  rcases le_total x m with h'|h'
  · exact (hc x hx h').le
  have hy : m ∈ u.s.I := ⟨hm.le,h'.trans hx.2⟩
  have hG (t : ℝ) : HasDerivAt G (w/100*t) t := by
    refine ((((hasDerivAt_id' t).pow 2).const_add (m^2)).const_mul (w/200)).congr_deriv ?_
    ring
  refine contact h' (fun t _ => (hG t).continuousAt.continuousWithinAt)
    (p.Dcont.mono (subspan hy hx)) (hc m hy le_rfl) ?_
  intro t ht he
  have hi := inside hy hx ht
  have hs := interior_subset hi
  have ht' := hm.trans ht.1
  have h₁ : 1*u.D t ≤ u.z t := by
    refine le_trans ?_ (p.z_lower hd hm h ha.le hw hw' hz hs)
    unfold G at he
    linarith only [he,mul_pos hw (sq_pos_of_pos hm),mul_nonneg hw.le (sq_nonneg t)]
  refine ⟨_,_,hG t,p.D' hi,lt_of_lt_of_le ?_ (p.D_lower_rate hd hs zero_le_one h₁)⟩
  unfold G at he
  linarith only [he,h,ht.1,ht',pow_le_pow_left₀ hm.le ht.1.le 2,
    mul_le_mul_of_nonneg_right (p.ok.small hs) ht'.le,
    mul_le_mul_of_nonneg_right hw' (add_nonneg (sq_nonneg m) (sq_nonneg t)),
    mul_le_mul_of_nonneg_right hw' ht'.le]

end Run.Valid

open Circuit
variable {b : Block} {w : Windows b} {θ : Params} {h ρ C α m β : ℝ} {B : ℝ → ℝ}

lemma Closing.height_small (p : Closing w.minus.big C β B)
    (g : Regular b θ) (hh : h ∈ W w θ) (hp : 0 < ρ)
    (hs : Sections w θ (2*ρ)) (hd : 0 ≤ d θ) (hm : 0 < m)
    (h' : d θ ≤ m/100) (ha : a θ = m^2)
    (hα : 0 < α) (hα' : α ≤ 1)
    (hb : β ≤ slopeBound ρ (1/(α/200))) (hl : logSlope b θ B h = 0) :
    centralHeight b θ h < α*m^2 := by
  by_contra! hz
  have q := normal_shared hh g
  apply (p.slope_negative g q hh hp hs (show 0 ≤ 1/(α/200) by positivity) hm
    ?_ ?_ hb).ne hl
  · have v := q.pair.1
    apply v.controlled zero_le_one hm (by positivity) (show d θ ≤ 1*m by linarith)
    exact fun _ ht => v.D_lower hd hm h' ha hα hα' (by rw [runAt_initial]; exact hz) ht
  · have v := q.pair.2
    apply v.controlled zero_le_one hm (by positivity) (show d θ ≤ 1*m by linarith)
    exact fun _ ht => v.D_lower hd hm h' ha hα hα' (by rw [runAt_initial]; exact hz) ht

end I41.Count
