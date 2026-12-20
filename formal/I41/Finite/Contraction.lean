module

public import I41.Finite.Variation

@[expose] public section

/-! A bound on the log derivative distortion that stays uniform
as the minimum positive horizontal speed tends to zero. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Finite
open Lower I41.Count

namespace Neck
variable (s : Neck)
def ratio (t h : ℝ) := s.J t h/s.a t
def loss (t h : ℝ) := s.c*s.J t h/(s.a t)^2
def rate (t h : ℝ) := (s.first t (s.path t h)*s.a t-deriv s.a t)*s.J t h/(s.a t)^2

namespace Passage
variable {s : Neck} {t h : ℝ}

lemma first_scale (p : s.Passage h) (ht : t ∈ T) :
    s.first t (s.path t h)*s.a t ≤ -(3/4)*s.c := by
  have hv := p.value ht
  have ha := p.passing _ ht
  have hz : s.a t^2 ≤ s.a t*s.a t := (sq _).le
  have H : s.a t/s.path t h^2*s.a t ≥ 1 := by
    rw [div_mul_eq_mul_div,ge_iff_le,le_div_iff₀ (sq_pos_of_pos hv.1),one_mul]
    exact (pow_le_pow_left₀ hv.1.le (p.bounds _ ht).2 2).trans hz
  have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp (p.bound₁ t ht _ hv)).2 ha.le
  have h₂ : (-s.a t/s.path t h^2+dh s.b t (s.path t h))*s.a t ≤ -(3/4) := by
    rw [neg_div]
    linarith only [H,h₁,p.height t ht,p.small]
  unfold first
  linarith only [mul_le_mul_of_nonneg_left h₂ p.forward.le]

lemma second_scale (p : s.Passage h) (ht : t ∈ T) :
    |s.second t (s.path t h)| *s.a t^2 ≤ 129*s.c := by
  have hv := p.value ht
  have hp := hv.1
  have ha := p.passing _ ht
  have hu : s.a t ≤ 4*s.path t h := by linarith only [(p.bounds _ ht).1]
  have H : 2*s.a t/(s.path t h)^3*(s.a t)^2 ≤ 128 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos hp 3)]
    linarith only [pow_le_pow_left₀ ha.le hu 3]
  have hh : s.a t ≤ 1 := by linarith only [p.height t ht,p.small]
  have h₁ := mul_le_mul (p.bound₂ t ht _ hv) (pow_le_pow_left₀ ha.le hh 2)
    (sq_nonneg _) zero_le_one
  rw [second,abs_mul,abs_of_pos p.forward,mul_assoc,mul_comm (129:ℝ)]
  apply mul_le_mul_of_nonneg_left _ p.forward.le
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (sq_nonneg _)).trans ?_
  rw [abs_of_pos (show 0 < 2*s.a t/(s.path t h)^3 by positivity)]
  linarith only [H,h₁]

lemma third_scale (p : s.Passage h) (ht : t ∈ T) :
    |s.third t (s.path t h)| *s.a t^3 ≤ 1537*s.c := by
  have hv := p.value ht
  have hp := hv.1
  have ha := p.passing _ ht
  have hu : s.a t ≤ 4*s.path t h := by linarith only [(p.bounds _ ht).1]
  have H : 6*s.a t/(s.path t h)^4*(s.a t)^3 ≤ 1536 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos hp 4)]
    linarith only [pow_le_pow_left₀ ha.le hu 4]
  have hh : s.a t ≤ 1 := by linarith only [p.height t ht,p.small]
  have h₁ := mul_le_mul (p.bound₃ t ht _ hv) (pow_le_pow_left₀ ha.le hh 3)
    (pow_nonneg ha.le 3) zero_le_one
  rw [third,abs_mul,abs_of_pos p.forward,mul_assoc,mul_comm (1537:ℝ)]
  apply mul_le_mul_of_nonneg_left _ p.forward.le
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg ha.le 3)).trans ?_
  rw [neg_mul,neg_div,abs_neg,abs_of_pos (show 0 < 6*s.a t/(s.path t h)^4 by positivity)]
  linarith only [H,h₁]

lemma ratio_pos (p : s.Passage h) (ht : t ∈ T) : 0 < s.ratio t h :=
  div_pos (p.J_pos ht) (p.passing _ ht)

lemma loss_pos (p : s.Passage h) (ht : t ∈ T) : 0 < s.loss t h :=
  div_pos (mul_pos p.forward (p.J_pos ht)) (sq_pos_of_pos (p.passing _ ht))

lemma rate_le (p : s.Passage h) (ht : t ∈ T) : s.rate t h ≤ -s.loss t h/2 := by
  have hp := p.passing t ht
  have H : s.first t (s.path t h)*s.a t-deriv s.a t ≤ -s.c/2 := by
    linarith only [p.first_scale ht,(abs_le.mp (p.speed _ ht).2).1,p.forward]
  unfold rate loss
  field_simp
  linarith only [mul_le_mul_of_nonneg_right H (p.J_pos ht).le]

lemma ratio_cont (p : s.Passage h) : ContinuousOn (fun x => s.ratio x h) T :=
  p.J_cont.div p.a_cont fun _ ht => (p.passing _ ht).ne'

lemma ratio_t (p : s.Passage h) (ht : t ∈ interior T) :
    HasDerivAt (fun x => s.ratio x h) (s.rate t h) t := by
  have hv := interior_subset ht
  refine ((p.J_t ht).div (p.speed _ hv).1.hasDerivAt (p.passing _ hv).ne').congr_deriv ?_
  unfold rate;ring

lemma ratio_anti (p : s.Passage h) : AntitoneOn (fun x => s.ratio x h) T := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) p.ratio_cont
    (fun _ ht => (p.ratio_t ht).differentiableAt.differentiableWithinAt)
  intro x hx
  rw [(p.ratio_t hx).deriv]
  linarith only [p.rate_le (interior_subset hx),p.loss_pos (interior_subset hx)]

lemma ratio_le (p : s.Passage h) (ht : t ∈ T) : s.ratio t h ≤ 1/s.a 0 := by
  have H := p.ratio_anti zero_T ht ht.1
  simpa only [ratio,p.J_init] using H

lemma slope (p : s.Passage h) (ht : t ∈ T) : deriv s.exit h ≤ s.a t/s.a 0 := by
  have H := p.ratio_le ht
  rw [ratio,div_le_iff₀ (p.passing t ht),one_div,inv_mul_eq_div] at H
  exact (p.J_anti ht one_T ht.2).trans H

end Passage
end Neck

namespace Neck.Passage
variable {s : Neck} {t h : ℝ}

lemma U_rate (p : s.Passage h) (ht : t ∈ T) :
    |s.second t (s.path t h)*s.J t h| ≤ 129*s.loss t h := by
  have ha := p.passing t ht
  have hj := p.J_pos ht
  rw [abs_mul,abs_of_pos hj,loss,← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos ha)]
  linarith only [mul_le_mul_of_nonneg_right (p.second_scale ht) hj.le]

lemma integrate (p : s.Passage h) (ht : t ∈ T)
    {C : ℝ} (hc : 0 ≤ C) {f : ℝ → ℝ}
    (h₀ : f 0 = 0) (hf : ContinuousOn f T)
    (hd : ∀ x ∈ interior T, ∃ z, HasDerivAt f z x ∧ |z| ≤ C*s.loss x h) :
    |f t| ≤ 2*C*(1/s.a 0) := by
  have hs := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  have H : |f t-f 0| ≤ -2*C*s.ratio t h-(-2*C*s.ratio 0 h) := by
    apply compare_abs ht.1 (hf.mono hs) ((continuousOn_const.mul p.ratio_cont).mono hs)
    intro x hx
    have hi : x ∈ interior T := by
      rw [show T = Icc (0:ℝ) 1 by rfl,interior_Icc]
      exact ⟨hx.1,hx.2.trans_le ht.2⟩
    obtain ⟨z,hz,hz'⟩ := hd _ hi
    refine ⟨_,_,hz,(p.ratio_t hi).const_mul _,?_⟩
    linarith only [hz',mul_le_mul_of_nonneg_left (p.rate_le (interior_subset hi)) hc]
  rw [h₀,sub_zero] at H
  linarith only [H,mul_nonneg hc (p.ratio_pos ht).le,mul_le_mul_of_nonneg_left (p.ratio_le zero_T) hc]

lemma U_bound (p : s.Passage h) (ht : t ∈ T) : |s.U t h| ≤ 258*(1/s.a 0) := by
  have H := p.integrate ht (by norm_num : (0:ℝ) ≤ 129) p.U_init p.U_cont
    (fun _ hx => ⟨_,p.U_t hx,p.U_rate (interior_subset hx)⟩)
  linarith only [H]

lemma W_rate (p : s.Passage h) (ht : t ∈ T) :
    |s.third t (s.path t h)*s.J t h^2+s.second t (s.path t h)*s.J t h*s.U t h| ≤
      40000*(1/s.a 0)*s.loss t h := by
  have ha := p.passing t ht
  have hj := p.J_pos ht
  have h₀ := p.passing 0 zero_T
  have hl := p.loss_pos ht
  have h₁ : |s.third t (s.path t h)*s.J t h^2| ≤ 1537*(s.ratio t h*s.loss t h) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg (s.J t h)),ratio,loss]
    field_simp
    exact p.third_scale ht
  have h₂ := mul_le_mul (p.U_rate ht) (p.U_bound ht) (abs_nonneg _) (by positivity)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (s.second _ _ * s.J _ _)]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right (p.ratio_le ht) hl.le,
    mul_pos (one_div_pos.mpr h₀) hl]

lemma W_bound (p : s.Passage h) (ht : t ∈ T) :
    |s.W t h| ≤ 80000*(1/s.a 0)^2 := by
  have hp := p.passing 0 zero_T
  have H := p.integrate ht (by positivity : 0 ≤ 40000*(1/s.a 0)) p.W_init p.W_cont
    (fun _ hx => ⟨_,p.W_t hx,p.W_rate (interior_subset hx)⟩)
  linarith only [H]

theorem estimates (p : s.Passage h) (ht : t ∈ T) :
    ContDiffAt ℝ (⊤ : ℕ∞) s.exit h ∧
    0 < deriv s.exit h ∧ deriv s.exit h ≤ s.a t/s.a 0 ∧
    |deriv (logD s.exit) h| ≤ 258*(1/s.a 0) ∧
    |deriv (deriv (logD s.exit)) h| ≤ 80000*(1/s.a 0)^2 :=
  ⟨(p.joint one_T).smooth one_T,p.J_pos one_T,p.slope ht,p.U_bound one_T,p.W_bound one_T⟩

end Neck.Passage

end I41.Finite
