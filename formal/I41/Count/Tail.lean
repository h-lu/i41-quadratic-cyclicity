module

public import I41.Count.Sign

@[expose] public section

/-! On the tail after first contact the logarithmic variation falls
at least as fast as t to the power −3/2. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
set_option maxRecDepth 4096

namespace Run.Hit
variable {u : Run} {m y t x : ℝ}

lemma tail (p : u.Hit m y x) (ht : t ∈ Icc x u.s.T) : t ∈ u.s.I :=
  subspan p.at_hit p.last ht

lemma late_lower (p : u.Hit m y x) (ht : t ∈ Icc x u.s.T) : level/2*t^2 ≤ u.z t := by
  have hx := p.pos
  let G (v : ℝ) := level/2*v^2
  have hG (v : ℝ) : HasDerivAt G (level*v) v := by
    refine (((hasDerivAt_id' v).pow 2).const_mul (level/2)).congr_deriv ?_
    ring
  have hs := p.tail ht
  refine I41.Count.contact ht.1 (fun _ hv => (hG _).continuousAt.continuousWithinAt)
    (p.zcont.mono (subspan p.at_hit hs)) ?_ ?_
  · rw [p.contact]
    unfold G level; nlinarith only [sq_pos_of_pos hx]
  · intro v hv he
    have hi := inside p.at_hit hs hv
    have hk := interior_subset hi
    have hp := hx.trans hv.1
    have hz : 1/2*u.D v ≤ u.z v := by
      unfold D Arm.den
      unfold G level at he
      linarith only [he,(abs_le.mp (p.A_late hk (p.lower.trans hv.1.le))).2,sq_nonneg v]
    refine ⟨_,_,hG v,p.z' hi,lt_of_lt_of_le ?_ (p.z_lower_rate hk (by norm_num) hz)⟩
    unfold G level at he
    unfold level
    linarith only [he,hp,mul_le_mul_of_nonneg_right (p.ok.small hk) hp.le]

lemma late_upper (p : u.Hit m y x) (ht : t ∈ Icc x u.s.T) : u.z t ≤ 3/5*t^2 := by
  have hx := p.pos
  let G (v : ℝ) := 3/5*v^2
  have hG (v : ℝ) : HasDerivAt G (6/5*v) v := by
    refine (((hasDerivAt_id' v).pow 2).const_mul (3/5)).congr_deriv ?_
    ring
  have hs := p.tail ht
  refine I41.Count.contact ht.1 (p.zcont.mono (subspan p.at_hit hs))
    (fun _ _ => (hG _).continuousAt.continuousWithinAt) ?_ ?_
  · rw [p.contact]
    unfold G level; nlinarith only [sq_pos_of_pos hx]
  · intro v hv he
    have hi := inside p.at_hit hs hv
    have hk := interior_subset hi
    have hp := hx.trans hv.1
    have hz : u.z v/u.D v ≤ 11/10 := by
      rw [div_le_iff₀ (p.Dpos hk),D,Arm.den]
      unfold G at he
      linarith only [he,(abs_le.mp (p.A_late hk (p.lower.trans hv.1.le))).1,sq_nonneg v]
    refine ⟨_,_,p.z' hi,hG v,?_⟩
    have h₁ := mul_le_mul (p.ok.f_bounds hk).2 hz (div_nonneg (p.zpos hk).le (p.Dpos hk).le)
      (show 0 ≤ 101/100*v by positivity)
    rw [← mul_div_assoc] at h₁
    unfold G at he
    linarith only [he,h₁,hp,mul_le_mul_of_nonneg_right (p.ok.small hk) hp.le,
      mul_le_mul_of_nonneg_right (abs_lt.mp (p.ok.k_bound _ hk)).2.le (p.zpos hk).le]

lemma late_ratio (p : u.Hit m y x) (ht : t ∈ Icc x u.s.T) :
    99/100 ≤ u.z t/u.D t ∧ u.z t/u.D t ≤ 2 := by
  have hs := p.tail ht
  have ha := abs_le.mp (p.A_late hs (p.lower.trans ht.1))
  have h := p.late_lower ht
  unfold level at h
  rw [le_div_iff₀ (p.Dpos hs),div_le_iff₀ (p.Dpos hs),D,Arm.den]
  constructor <;> linarith only [ha.1,ha.2,h,sq_nonneg t]

lemma late_mass (p : u.Hit m y x) (ht : t ∈ Icc x u.s.T) :
    3/2*u.J t ≤ t*u.mass t := by
  have hs := p.tail ht
  have hp := p.pos.trans_le ht.1
  have hd := p.Dpos hs
  have hj := p.Jpos t hs
  have h₁ : u.D t ≤ 61/100*t^2 := by
    unfold D Arm.den
    linarith only [p.late_upper ht,(abs_le.mp (p.A_late hs (p.lower.trans ht.1))).2,sq_nonneg t]
  have h₂ := mul_le_mul (p.ok.f_bounds hs).1 (p.late_ratio ht).1 (by norm_num) (p.ok.f_nonneg hs)
  have h₃ : 3/2*u.D t ≤ t*(u.s.f t*(u.z t/u.D t)) := by
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hp.le,sq_nonneg t]
  have h₄ := mul_le_mul_of_nonneg_right h₃ hj.le
  have he : t*(u.s.f t*(u.z t/u.D t))*u.J t = t*u.mass t*u.D t := by
    unfold mass;field_simp
  rw [he] at h₄
  exact le_of_mul_le_mul_right (by linarith only [h₄]) hd

lemma late_J (p : u.Hit m y x) (ht : t ∈ Icc x u.s.T) :
    t*u.J t ≤ x*u.J x := by
  have hs := p.tail ht
  have hc : ContinuousOn (fun t => t*u.J t) u.s.I := continuousOn_id.mul p.Jcont
  have H : -(x*u.J x) ≤ -(t*u.J t) := by
    refine growth (f:=fun v => -(v*u.J v)) ht.1 (hc.neg.mono (subspan p.at_hit hs)) ?_
    intro v hv
    have hi := inside p.at_hit hs hv
    refine ⟨_,((hasDerivAt_id' v).mul (p.J' _ hi)).neg,?_⟩
    have h₁ := p.late_mass (show v ∈ Icc x u.s.T from ⟨hv.1.le,hv.2.le.trans ht.2⟩)
    linarith only [h₁,p.Jpos v (interior_subset hi)]
  exact neg_le_neg_iff.mp H

end Run.Hit

namespace Run.Hit
variable {u : Run} {m y t x : ℝ}

lemma tail_integral (p : u.Hit m y x) (ht : t ∈ Icc x u.s.T)
    {A : ℝ} (hA : 0 ≤ A) {f : ℝ → ℝ} (hf : ContinuousOn f u.s.I)
    (hd : ∀ v ∈ Ioo x t, ∃ z, HasDerivAt f z v ∧ |z| ≤ A*|u.drift v|) :
    |f t-f x| ≤ A*(12*u.s.L x*u.J x) := by
  let g (v : ℝ) := A*((-4*u.s.d/x-12*v)*u.J v)
  have hg : ContinuousOn g u.s.I :=
    continuousOn_const.mul ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).mul p.Jcont)
  have hs := subspan p.at_hit (p.tail ht)
  have H : |f t-f x| ≤ g t-g x := by
    apply compare_abs ht.1 (hf.mono hs) (hg.mono hs)
    intro v hv
    have hi := inside p.at_hit (p.tail ht) hv
    have hk := interior_subset hi
    have hp := p.pos.trans hv.1
    have h₁ := p.late_mass (show v ∈ Icc x u.s.T from ⟨hv.1.le,hv.2.le.trans ht.2⟩)
    have h₂ : |u.s.l v| ≤ 4*(u.s.d/x+v) := by
      refine (p.ok.l_bound p.pole hk hp).trans ?_
      rw [Arm.L]
      linarith only [div_le_div_of_nonneg_left p.pole p.pos hv.1.le]
    obtain ⟨z,hz,hz'⟩ := hd v hv
    refine ⟨_,_,hz,(((((hasDerivAt_id' v).const_mul 12).const_sub (-4*u.s.d/x)).mul
      (p.J' _ hi)).const_mul A),hz'.trans (mul_le_mul_of_nonneg_left ?_ hA)⟩
    rw [p.drift_eq hi,abs_mul,abs_of_nonneg (p.mass_nonneg hk)]
    have h₃ := mul_le_mul_of_nonneg_right h₂ (p.mass_nonneg hk)
    rw [show -4*u.s.d/x = -4*(u.s.d/x) by ring]
    linarith only [h₁,h₃]
  refine H.trans ?_
  have hu : g t ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos hA
    apply mul_nonpos_of_nonpos_of_nonneg _ (p.Jpos t (p.tail ht)).le
    exact sub_nonpos.mpr (le_trans (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) p.pole) p.pos.le)
      (mul_nonneg (by norm_num) (p.tail ht).1))
  have h₁ : -g x ≤ A*(12*u.s.L x*u.J x) := by
    unfold g Arm.L
    rw [← mul_neg,← neg_mul,show -4*u.s.d/x = -4*(u.s.d/x) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (by linarith only [div_nonneg p.pole p.pos.le]) (p.Jpos _ p.at_hit).le) hA
  linarith only [hu,h₁]

lemma late_U (p : u.Hit m y x) (ht : t ∈ Icc x u.s.T) : |u.U t| ≤ 56*y := by
  have H := p.tail_integral ht zero_le_one p.Ucont (fun v hv =>
    ⟨_,p.U' _ (inside p.at_hit (p.tail ht) hv),by rw [one_mul]⟩)
  have h := abs_add_le (u.U t-u.U x) (u.U x)
  rw [sub_add_cancel] at h
  have h₁ := mul_le_mul (p.L_upper p.m_le p.upper) (p.J_le p.at_hit)
    (p.Jpos _ p.at_hit).le (show 0 ≤ 2*y by linarith only [p.ypos])
  linarith only [H,h,h₁,p.U_bound p.at_y]

lemma late_rate (p : u.Hit m y x) (ht : t ∈ Icc x u.s.T) : |u.rate t| ≤ 1/10^32 := by
  have h := (p.J_anti p.at_hit (p.tail ht) ht.1).trans p.J_hit
  linarith only [h,p.rate_abs (p.tail ht) (p.late_ratio ht).2,p.late_U ht,
    p.small_b,p.small]

lemma late_B (p : u.Hit m y x) (ht : t ∈ Icc x u.s.T) :
    1/10^22*(u.s.L x*u.J x) ≤ u.s.e*u.B t := by
  have H := p.tail_integral ht (by norm_num : (0:ℝ) ≤ 1/10^32) p.Bcont (fun v hv => by
    refine ⟨_,p.B' _ (inside p.at_hit (p.tail ht) hv),?_⟩
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (p.late_rate ⟨hv.1.le,hv.2.le.trans ht.2⟩) (abs_nonneg _))
  have h : |u.s.e*(u.B t-u.B x)| ≤ 1/10^32*(12*u.s.L x*u.J x) := by
    rw [abs_mul,p.ok.abs_e,one_mul]; exact H
  linarith only [(abs_le.mp h).1,p.B_hit,mul_pos (Arm.L_pos p.pole p.pos) (p.Jpos _ p.at_hit)]

end Run.Hit

end I41.Count
