module

public import I41.Count.Pinned
public import I41.Count.Orientation

@[expose] public section

/-! A uniform bound on logarithmic gain when the denominator admits a
quadratic lower bound. The proof uses a rational primitive. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
open Circuit
set_option maxRecDepth 4096

namespace Arm.Ok
variable {s : Arm} {x : ℝ}

lemma short_b (p : s.Ok) : |s.b| ≤ 1/1000000 := p.common.le.trans tiny_le

lemma k_lower (p : s.Ok) (hx : x ∈ s.I) : -3 ≤ s.e*((1-s.b)*s.k x) := by
  have h : |s.e*((1-s.b)*s.k x)| ≤ 3 := by
    rw [abs_mul,p.abs_e,one_mul,abs_mul]
    have hb : |1-s.b| ≤ 11/10 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_one]
      linarith [p.short_b]
    exact (mul_le_mul hb (p.k_bound _ hx).le (abs_nonneg _) (by norm_num)).trans (by norm_num)
  exact (abs_le.mp h).1

lemma j_lower (p : s.Ok) (hx : x ∈ s.I) : -2*max s.d 0 ≤ s.e*s.j x := by
  have he : s.e*s.j x = s.w x*(-s.d+x^2*s.c x) := by
    rw [j,← mul_assoc,← mul_assoc,← sq,p.e_sq,one_mul]
  rw [he]
  have hc : 0 ≤ s.c x := by linarith [(p.c_bound _ hx).1]
  have hw := p.w_pos hx
  have hd := mul_le_mul (show s.w x ≤ 2 by linarith [(p.w_bound _ hx).2])
    (le_refl (max s.d 0)) (le_max_right _ _) (by norm_num)
  linarith only [hd,mul_le_mul_of_nonneg_left (le_max_left s.d 0) hw.le,
    mul_nonneg hw.le (mul_nonneg (sq_nonneg x) hc)]

end Arm.Ok

namespace Run
variable {u : Run} {C m ρ x : ℝ}

def Controlled (u : Run) (C m : ℝ) :=
  ∀ t ∈ u.s.I, u.s.d*(m^2+t^2) ≤ C*m*u.D t

lemma Valid.controlled_nonpos (_p : u.Valid) (hd : u.s.d ≤ 0) :
    u.Controlled 0 1 := by
  intro t _
  rw [zero_mul,zero_mul]
  exact mul_nonpos_of_nonpos_of_nonneg hd (by positivity)

lemma Valid.controlled (_p : u.Valid) {B κ : ℝ} (hB : 0 ≤ B)
    (hm : 0 < m) (hk : 0 < κ) (hd : u.s.d ≤ B*m)
    (hD : ∀ t ∈ u.s.I, κ*(m^2+t^2) ≤ u.D t) :
    u.Controlled (B/κ) m := by
  intro t ht
  have he : B/κ*m*u.D t = B*m*u.D t/κ := by ring
  rw [he,le_div_iff₀ hk]
  have h₁ := mul_le_mul_of_nonneg_right hd (add_nonneg (sq_nonneg m) (sq_nonneg t))
  linarith only [mul_le_mul_of_nonneg_left (hD t ht) (mul_nonneg hB hm.le),
    mul_le_mul_of_nonneg_right h₁ hk.le]

lemma Valid.point_loss (p : u.Valid) (hc : 0 ≤ C) (hm : 0 < m)
    (h : u.Controlled C m) (hx : x ∈ u.s.I) :
    -3-4*C*m/(m+x)^2 ≤ u.s.e*((1-u.s.b)*u.s.k x+u.s.j x/u.D x) := by
  have hd := p.Dpos hx
  have hx' := hx.1
  have hm' : 0 < m+x := by positivity
  have he : max u.s.d 0*(m^2+x^2) ≤ C*m*u.D x := by
    rcases le_total 0 u.s.d with h'|h'
    · rw [max_eq_left h']; exact h x hx
    · rw [max_eq_right h',zero_mul]; positivity
  have hu : max u.s.d 0*(m+x)^2 ≤ 2*C*m*u.D x := by
    linarith only [he,mul_le_mul_of_nonneg_left
      (show (m+x)^2 ≤ 2*(m^2+x^2) by nlinarith [sq_nonneg (m-x)]) (le_max_right u.s.d 0)]
  have H : - (4*C*m/(m+x)^2) ≤ u.s.e*u.s.j x/u.D x := by
    rw [← neg_div,div_le_div_iff₀ (sq_pos_of_pos hm') hd]
    linarith only [hu,mul_le_mul_of_nonneg_right (p.ok.j_lower hx) (sq_nonneg (m+x))]
  rw [mul_add,← mul_div_assoc]
  linarith only [H,p.ok.k_lower hx]

lemma Valid.loss (p : u.Valid) (hc : 0 ≤ C) (hm : 0 < m)
    (h : u.Controlled C m) :
    -3-4*C ≤ u.s.e*(u.M u.s.T-u.M 0) := by
  let G (x : ℝ) := -3*x-4*C*x/(m+x)
  have hG : ContinuousOn G u.s.I := by
    exact (continuousOn_const.mul continuousOn_id).sub ((continuousOn_const.mul continuousOn_id).div
      (continuousOn_const.add continuousOn_id) (fun t ht => (add_pos_of_pos_of_nonneg hm ht.1).ne'))
  have H : G u.s.T-G 0 ≤ u.s.e*u.M u.s.T-u.s.e*u.M 0 := by
    apply compare_change p.ok.pos.le hG (continuousOn_const.mul p.Mcont)
    intro t ht
    have hi : t ∈ interior u.s.I := by rwa [Arm.I,interior_Icc]
    have ht' := interior_subset hi
    have hn := (add_pos_of_pos_of_nonneg hm ht'.1).ne'
    have id' := hasDerivAt_id' t
    refine ⟨_,_,?_,(p.M' t hi).const_mul _,p.point_loss hc hm h ht'⟩
    refine ((id'.const_mul (-3)).sub (((id'.const_mul (4*C)).div
      (id'.const_add m) hn))).congr_deriv ?_
    ring
  have H' : 4*C*u.s.T/(m+u.s.T) ≤ 4*C := by
    rw [div_le_iff₀ (add_pos hm p.ok.pos)]
    nlinarith
  simp only [G,mul_zero,zero_div,sub_zero] at H
  linarith only [H,H',p.ok.small p.last]

lemma Pinned.obs_lower (p : u.Pinned ρ) (hc : 0 ≤ C) (hm : 0 < m)
    (h : u.Controlled C m) :
    -3-4*C+3*log ρ ≤ u.s.e*(u.obs-u.M 0) := by
  have hz : |u.s.e*(u.obs-u.M u.s.T)| ≤ -3*log ρ := by
    rw [abs_mul,p.ok.abs_e,one_mul]; exact p.correction
  linarith only [(abs_le.mp hz).1,p.loss hc hm h]

end Run

variable {b : Block} {w : Windows b} {θ : Params} {h ρ C M m β : ℝ} {B r : ℝ → ℝ}

def slopeBound (ρ M : ℝ) := exp (-7-8*M+6*log ρ)

lemma slopeBound_pos (ρ M : ℝ) : 0 < slopeBound ρ M := exp_pos _

theorem Closing.slope_negative (p : Closing w.minus.big C β B)
    (g : Regular b θ) (q : Shared b θ r h) (hh : h ∈ W w θ) (hp : 0 < ρ)
    (hs : Sections w θ (2*ρ)) (hc : 0 ≤ M) (hm : 0 < m)
    (h₁ : (runAt b θ r 1 h).Controlled M m)
    (h₂ : (runAt b θ r (-1) h).Controlled M m)
    (hb : β ≤ slopeBound ρ M) : logSlope b θ B h < 0 := by
  obtain ⟨q₁,q₂⟩ := q.pinned g hh hp hs
  have H₁ := q₁.obs_lower hc hm h₁
  have H₂ := q₂.obs_lower hc hm h₂
  rw [show (runAt b θ r 1 h).s.e = 1 from rfl] at H₁
  rw [show (runAt b θ r (-1) h).s.e = -1 from rfl,runAt_initial_M] at H₂
  obtain ⟨_,hd,hd'⟩ := p.at_exit hh
  have hD := log_le_log hd (hd'.trans hb)
  rw [slopeBound,log_exp] at hD
  rw [p.log_eq g hh q,logD,minus_terminal]
  linarith only [hD,H₁,H₂]

theorem Closing.nonpositive_pole (p : Closing w.minus.big C β B)
    (g : Regular b θ) (hp : 0 < ρ) (hs : Sections w θ (2*ρ))
    (hd : d θ ≤ 0) (hb : β ≤ slopeBound ρ 0) :
    ∀ h ∈ W w θ, logSlope b θ B h < 0 := by
  intro h hh
  have q := normal_shared hh g
  exact p.slope_negative g q hh hp hs le_rfl zero_lt_one
    (q.pair.1.controlled_nonpos hd) (q.pair.2.controlled_nonpos hd) hb

theorem nonpositive_pole_count (hb : Small b) (hw : Admissible w) :
    ∃ β > 0, ∀ᶠ θ in 𝓝 Circuit.center, d θ ≤ 0 →
      ∀ (C : ℝ) (B : ℝ → ℝ), Closing w.minus.big C β B →
      AtMost (W w θ) (logSlope b θ B) 0 ∧ AtMost (W w θ) (delta b θ B) 1 := by
  obtain ⟨ε,he,hs⟩ := hw
  let ρ := ε/2
  have hp : 0 < ρ := half_pos he
  refine ⟨slopeBound ρ 0,slopeBound_pos _ _,?_⟩
  filter_upwards [hb.regular,hs] with θ g H
  intro hd C B p
  have hneg := p.nonpositive_pole g hp (by rw [show 2*ρ=ε by unfold ρ;ring];exact H) hd le_rfl
  refine ⟨no_zeros (fun h hh => (hneg h hh).ne),?_⟩
  apply AtMost.rolle (n := 0) _ (W_interval w g.toGood)
    (fun _ hx => (p.delta_smooth g.toGood hx).continuousAt.continuousWithinAt)
  apply no_zeros
  intro h hh
  rw [(p.delta_deriv g.toGood hh).deriv]
  exact (sub_pos.mpr (exp_lt_one_iff.mpr (hneg _ hh))).ne'

end I41.Count
