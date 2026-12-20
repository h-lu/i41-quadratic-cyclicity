module

public import I41.Count.Layer

@[expose] public section

/-! The fraction D(1-J)/z remains close to one. Its initial value
comes from the chosen phase. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
set_option maxRecDepth 4096

lemma abs_contact {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (ha : |f a| < g a)
    (hd : ∀ q : ℝ, q=1 ∨ q = -1 → ∀ x ∈ Ioo a b, q*f x = g x →
      ∃ u v, HasDerivAt f u x ∧ HasDerivAt g v x ∧ q*u < v) :
    |f b| ≤ g b := by
  have H (q : ℝ) (hq : q=1 ∨ q = -1) : q*f b ≤ g b := by
    apply contact (f:=fun t => q*f t) hab (continuousOn_const.mul hf) hg
    · rcases hq with rfl|rfl <;> linarith only [(abs_lt.mp ha).1,(abs_lt.mp ha).2]
    · intro t ht he
      obtain ⟨u,v,h₁,h₂,h₃⟩ := hd q hq t ht he
      exact ⟨_,_,h₁.const_mul q,h₂,h₃⟩
  exact abs_le.mpr ⟨by linarith only [H _ (Or.inr rfl)],by linarith only [H _ (Or.inl rfl)]⟩

namespace Run.Layer
variable {u : Run} {m y t x q G : ℝ}

lemma frac_initial (p : u.Layer m y) : |u.fraction 0-1| < 4*y := by
  have h₁ : 1/2 < 1-u.s.b := by linarith [le_abs_self u.s.b,p.ok.short_b]
  have h₂ : (u.fraction 0-1)*(1-u.s.b) = u.s.b := by linarith only [p.normalized]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1-u.s.b by linarith)
  rw [← abs_of_pos (show 0 < 1-u.s.b by linarith),← abs_mul,h₂,abs_of_pos (show 0 < 1-u.s.b by linarith)]
  linarith only [p.small_b,p.ypos,mul_lt_mul_of_pos_left h₁ p.ypos]

lemma force_inner (p : u.Layer m y) (ht : t ∈ Icc 0 y) (hm : m ≤ x) (hx : t ≤ x) :
    |u.s.f t*u.s.b+u.s.j t| ≤ 8*y*x := by
  have hs := p.inner ht
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (p.ok.f_nonneg hs)]
  have h₁ := mul_le_mul (p.ok.f_bounds hs).2 p.small_b (abs_nonneg _)
    (show 0 ≤ 101/100*t by linarith [ht.1])
  linarith only [h₁,p.ok.j_abs p.pole hs,p.small_d,
    mul_le_mul_of_nonneg_left hm p.ypos.le,mul_le_mul_of_nonneg_left hx p.ypos.le,
    mul_le_mul ht.2 hx ht.1 p.ypos.le,mul_nonneg p.ypos.le (p.mpos.le.trans hm)]

lemma frac_test (p : u.Layer m y) (ht : t ∈ u.s.I)
    (hq : q=1 ∨ q = -1) (hG : 0 ≤ G) (hG' : G ≤ 1)
    (he : q*(u.fraction t-1) = G) :
    q*(((u.s.f t*u.s.b+u.s.j t)*u.fraction t+u.s.f t*(1-u.fraction t))/u.D t) ≤
      (2*|u.s.f t*u.s.b+u.s.j t|-u.s.f t*G)/u.D t := by
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (p.Dpos ht).le
  have h : |q*u.fraction t| ≤ 2 := by
    rw [show q*u.fraction t = q+G by linarith only [he]]
    rcases hq with rfl|rfl <;> apply abs_le.mpr <;> constructor <;> linarith only [hG,hG']
  have h' : (q*u.fraction t)*(u.s.f t*u.s.b+u.s.j t) ≤ 2*|u.s.f t*u.s.b+u.s.j t| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  linarith only [h',congrArg (fun a => u.s.f t*a) he]

lemma frac_early (p : u.Layer m y) (hx : x ∈ Icc 0 m) :
    |u.fraction x-1| ≤ 54*y := by
  let g (t : ℝ) := 4*y+(50*y/m)*t
  have hm := p.mpos
  have hy := p.ypos
  have hG (t : ℝ) : HasDerivAt g (50*y/m) t :=
    (((hasDerivAt_id' t).const_mul (50*y/m)).const_add _).congr_deriv (by ring)
  have hu (t : ℝ) (ht : t ≤ m) : g t ≤ 54*y := by
    have h := mul_le_mul_of_nonneg_left ht (show 0 ≤ 50*y/m by positivity)
    rw [div_mul_cancel₀ _ hm.ne'] at h
    unfold g
    linarith only [h]
  have hs := subspan p.zero (subspan p.zero p.central hx)
  refine le_trans (abs_contact (f:=fun t => u.fraction t-1) hx.1
    ((p.frac_cont.sub continuousOn_const).mono hs)
    (fun t _ => (hG t).continuousAt.continuousWithinAt) ?_ ?_) (hu _ hx.2)
  · simpa only [g,mul_zero,add_zero] using p.frac_initial
  · intro q hq t ht he
    have hi := inside p.zero (subspan p.zero p.central hx) ht
    have hk := interior_subset hi
    have hv := ht.2.le.trans hx.2
    have hty : t ∈ Icc 0 y := ⟨ht.1.le,hv.trans p.core⟩
    have hg : 0 ≤ g t := by unfold g;have := ht.1;positivity
    have hg' : g t ≤ 1 := by linarith only [hu _ hv,p.small]
    refine ⟨_,_,(p.frac' hi).sub_const 1,hG t,(p.frac_test hk hq hg hg' he).trans_lt ?_⟩
    rw [div_lt_div_iff₀ (p.Dpos hk) hm]
    have hd := p.D_early hk (hv.trans (by linarith only [mul_le_mul_of_nonneg_right large_reachFactor hm.le,hm]))
    have h₁ := p.force_inner hty le_rfl hv
    linarith only [mul_le_mul_of_nonneg_right h₁ hm.le,
      mul_le_mul_of_nonneg_left hd hy.le,mul_pos hy (sq_pos_of_pos hm),
      mul_nonneg (mul_nonneg (p.ok.f_nonneg hk) hg) hm.le]

end Run.Layer

namespace Run.Layer
variable {u : Run} {m y x t : ℝ}

lemma frac_bound (p : u.Layer m y) (hx : x ∈ Icc 0 y) :
    |u.fraction x-1| ≤ 100*y := by
  rcases le_total x m with h|h
  · exact (p.frac_early ⟨hx.1,h⟩).trans (by linarith only [p.ypos])
  have hs := subspan p.central (p.inner hx)
  refine abs_contact (f:=fun t => u.fraction t-1) (g:=fun _ => 100*y) h
    ((p.frac_cont.sub continuousOn_const).mono hs) continuousOn_const ?_ ?_
  · linarith only [p.frac_early (right_mem_Icc.mpr p.mpos.le),p.ypos]
  · intro q hq t ht he
    have hi := inside p.central (p.inner hx) ht
    have hk := interior_subset hi
    have hv := ht.2.le.trans hx.2
    have ht' := p.mpos.trans ht.1
    have hg := show 0 ≤ 100*y by linarith only [p.ypos]
    have hg' := show 100*y ≤ 1 by linarith only [p.small]
    refine ⟨_,_,(p.frac' hi).sub_const 1,hasDerivAt_const _ _,
      (p.frac_test hk hq hg hg' he).trans_lt ?_⟩
    apply div_neg_of_neg_of_pos _ (p.Dpos hk)
    have h₁ := p.force_inner ⟨ht'.le,hv⟩ ht.1.le le_rfl
    linarith only [h₁,mul_le_mul_of_nonneg_right (p.ok.f_bounds hk).1 p.ypos.le,
      mul_pos ht' p.ypos]

lemma frac_range (p : u.Layer m y) (ht : t ∈ Icc 0 y) :
    1/2 ≤ u.fraction t ∧ u.fraction t ≤ 2 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (p.frac_bound ht)
  constructor <;> linarith only [h₁,h₂,p.small]

lemma z_ratio (p : u.Layer m y) (ht : t ∈ Icc 0 y) : u.z t/u.D t ≤ 2 := by
  have hs := p.inner ht
  rw [div_le_iff₀ (p.Dpos hs)]
  linarith only [p.frac_eq hs,mul_le_mul_of_nonneg_right (p.frac_range ht).1 (p.zpos hs).le,
    mul_le_mul_of_nonneg_left (p.F_le hs) (p.Dpos hs).le]

lemma F_bound (p : u.Layer m y) (ht : t ∈ Icc 0 y) : u.F t*u.D t ≤ 2*u.z t := by
  have hs := p.inner ht
  linarith only [p.frac_eq hs,mul_le_mul_of_nonneg_right (p.frac_range ht).2 (p.zpos hs).le]

lemma V_close (p : u.Layer m y) (ht : t ∈ Icc 0 y) :
    |u.V t-u.s.A t| ≤ 100*y*u.z t := by
  have hs := p.inner ht
  rw [p.V_eq hs,add_sub_cancel_left,abs_mul,abs_sub_comm,abs_of_pos (p.zpos hs)]
  exact mul_le_mul_of_nonneg_right (p.frac_bound ht) (p.zpos hs).le

lemma z_outer (p : u.Layer m y) (ha : y^3/4 ≤ u.s.e*u.s.A y)
    (hv : u.s.e = 1 → u.V y ≤ y^3/8) : level*y^2 ≤ u.z y := by
  have H := p.V_close (right_mem_Icc.mpr p.ypos.le)
  have h₁ : y^3/8 ≤ 100*y*u.z y := by
    rcases p.ok.sign with he|he
    · rw [he] at ha
      linarith only [ha,hv he,(abs_le.mp H).1]
    · rw [he] at ha
      linarith only [ha,p.Vpos p.mem,(abs_le.mp H).2,pow_pos p.ypos 3]
  apply le_of_mul_le_mul_left _ p.ypos
  unfold level
  linarith only [h₁,pow_pos p.ypos 3]

end Run.Layer

end I41.Count
