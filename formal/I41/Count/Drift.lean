module

public import I41.Count.Hit

@[expose] public section

/-! First variation on the central interval. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
set_option maxRecDepth 4096

lemma abs_rate {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, ∃ u, HasDerivAt f u x ∧ |u| ≤ M) :
    |f b-f a| ≤ M*(b-a) := by
  have H : |f b-f a| ≤ M*b-M*a := by
    refine compare_abs hab hf (continuousOn_const.mul continuousOn_id) ?_
    intro t ht
    obtain ⟨u,h₁,h₂⟩ := hd t ht
    exact ⟨_,_,h₁,(hasDerivAt_id' t).const_mul _,by simpa only [mul_one]⟩
  rwa [mul_sub]

namespace Run
variable {u : Run} {m y t x : ℝ}

lemma Valid.drift_abs (p : u.Valid) (ht : t ∈ u.s.I) :
    |u.drift t| = |u.s.j t| *(u.z t/u.D t)*u.J t/u.D t := by
  rw [drift,abs_div,abs_mul,abs_mul,abs_of_pos (p.zpos ht),abs_of_pos (p.Jpos _ ht),
    abs_of_nonneg (sq_nonneg (u.D t))]
  ring

lemma Valid.J₁_abs (p : u.Valid) (ht : t ∈ u.s.I) (hF : 0 ≤ u.F t) :
    |u.J₁ t| ≤ u.J t*(|u.U t|+|u.s.b| *u.F t+u.z t/u.D t*u.J t) := by
  rw [J₁_eq,abs_mul,abs_of_pos (p.Jpos _ ht)]
  apply mul_le_mul_of_nonneg_left _ (p.Jpos _ ht).le
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
  · rw [abs_mul,abs_of_nonneg hF]
  · rw [abs_of_nonneg (div_nonneg (mul_nonneg (p.zpos ht).le (p.Jpos _ ht).le) (p.Dpos ht).le),
      mul_div_right_comm]

lemma Valid.K_abs (p : u.Valid) (ht : t ∈ u.s.I) (hz : u.z t/u.D t ≤ 2) :
    |u.K t| ≤ |u.U t|+|u.s.b|+4*u.J t := by
  have h₁ : |1+u.s.b| ≤ 2 := by
    have H := abs_add_le (1:ℝ) u.s.b
    rw [abs_one] at H
    linarith only [H,p.ok.short_b]
  have h₂ : |1+u.s.b-u.z t/u.D t| ≤ 4 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (div_nonneg (p.zpos ht).le (p.Dpos ht).le)]
    linarith only [h₁,hz]
  refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) ?_)
  rw [abs_mul,abs_of_pos (p.Jpos _ ht),mul_comm]
  exact mul_le_mul_of_nonneg_right h₂ (p.Jpos _ ht).le

lemma Valid.rate_abs (p : u.Valid) (ht : t ∈ u.s.I) (hz : u.z t/u.D t ≤ 2) :
    |u.rate t| ≤ |u.U t|+|u.s.b|+8*u.J t := by
  refine (abs_add_le _ _).trans ?_
  have h₁ : 0 ≤ 2*u.z t*u.J t/u.D t := by
    have := p.zpos ht; have := p.Jpos _ ht; have := p.Dpos ht; positivity
  rw [abs_of_nonneg h₁,mul_div_right_comm,mul_div_assoc]
  linarith only [p.K_abs ht hz,mul_le_mul_of_nonneg_right hz (p.Jpos _ ht).le]

namespace Layer

lemma L_upper (p : u.Layer m y) (h : m ≤ t) (ht : t ≤ y) : u.s.L t ≤ 2*y := by
  have hh : u.s.d/t ≤ y := by
    rw [div_le_iff₀ (p.mpos.trans_le h)]
    exact p.small_d.trans (mul_le_mul_of_nonneg_left h p.ypos.le)
  unfold Arm.L
  linarith only [hh,ht]

lemma drift_core (p : u.Layer m y) (ht : t ∈ Icc 0 m) : |u.drift t| ≤ 24*y/m := by
  have hy := p.ypos
  have hm := p.mpos
  have hs : t ∈ Icc 0 y := ⟨ht.1,ht.2.trans p.core⟩
  have hv := p.inner hs
  have hj : |u.s.j t| ≤ 6*y*m := by
    have ht' := mul_le_mul (ht.2.trans p.core) ht.2 ht.1 hy.le
    linarith only [p.ok.j_abs p.pole hv,p.small_d,ht']
  rw [p.drift_abs hv,div_le_div_iff₀ (p.Dpos hv) hm]
  have h₁ := mul_le_mul hj (p.z_ratio hs) (div_nonneg (p.zpos hv).le (p.Dpos hv).le)
    (show 0 ≤ 6*y*m by positivity)
  have h₂ := mul_le_mul h₁ (p.J_le hv) (p.Jpos _ hv).le (show 0 ≤ 6*y*m*2 by positivity)
  have hd := p.D_early hv (ht.2.trans (by linarith only [mul_le_mul_of_nonneg_right large_reachFactor hm.le,hm]))
  linarith only [mul_le_mul_of_nonneg_right h₂ hm.le,mul_le_mul_of_nonneg_left hd hy.le]

lemma U_core (p : u.Layer m y) (ht : t ∈ Icc 0 m) : |u.U t| ≤ 24*y := by
  have h : |u.U t-u.U 0| ≤ 24*y/m*(t-0) := by
    have hs := subspan p.zero (subspan p.zero p.central ht)
    apply abs_rate ht.1 (p.Ucont.mono hs)
    intro x hx
    exact ⟨_,p.U' _ (inside p.zero (subspan p.zero p.central ht) hx),
      p.drift_core ⟨hx.1.le,hx.2.le.trans ht.2⟩⟩
  rw [p.initialU,sub_zero,sub_zero] at h
  have H := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 24*y/m by
    have := p.mpos;have := p.ypos;positivity)
  rw [div_mul_cancel₀ _ p.mpos.ne'] at H
  exact h.trans H

lemma U_bound (p : u.Layer m y) (ht : t ∈ Icc 0 y) : |u.U t| ≤ 32*y := by
  rcases le_total t m with h|h
  · exact (p.U_core ⟨ht.1,h⟩).trans (by linarith only [p.ypos])
  have hs := subspan p.central (p.inner ht)
  have H : |u.U t-u.U m| ≤ (-8*y)*u.J t-(-8*y)*u.J m := by
    apply compare_abs h (p.Ucont.mono hs) ((continuousOn_const.mul p.Jcont).mono hs)
    intro v hv
    have hi := inside p.central (p.inner ht) hv
    have hk := interior_subset hi
    refine ⟨_,_,p.U' _ hi,(p.J' _ hi).const_mul _,?_⟩
    rw [p.drift_eq hi,abs_mul,abs_of_nonneg (p.mass_nonneg hk)]
    have hl : |u.s.l v| ≤ 8*y := by
      linarith only [p.ok.l_bound p.pole hk (p.mpos.trans hv.1),p.L_upper hv.1.le (hv.2.le.trans ht.2)]
    linarith only [mul_le_mul_of_nonneg_right hl (p.mass_nonneg hk)]
  have h₁ := p.U_core (right_mem_Icc.mpr p.mpos.le)
  have h₂ := abs_add_le (u.U t-u.U m) (u.U m)
  rw [sub_add_cancel] at h₂
  linarith only [h₁,h₂,H,mul_pos p.ypos (p.Jpos _ (p.inner ht)),
    mul_le_mul_of_nonneg_left (p.J_le p.central) p.ypos.le]

lemma rate_bound (p : u.Layer m y) (ht : t ∈ Icc 0 y) : |u.rate t| ≤ 10 := by
  linarith only [p.rate_abs (p.inner ht) (p.z_ratio ht),p.U_bound ht,
    p.ok.short_b,p.J_le (p.inner ht),p.small]

end Layer
end Run

end I41.Count
