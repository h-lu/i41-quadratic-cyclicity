module

public import I41.Count.Drop

@[expose] public section

/-! Consequences at a zero of the logarithmic slope. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
open Circuit
set_option maxRecDepth 4096

variable {b : Block} {w : Windows b} {θ : Params} {C β ρ h e m r : ℝ} {B : ℝ → ℝ}

def half (b : Block) (θ : Params) (h e : ℝ) := runAt b θ (normalWeight b θ) e h

structure Root (w : Windows b) (θ : Params) (B : ℝ → ℝ) (C β ρ h : ℝ) : Prop where
  reg : Regular b θ
  input : h ∈ W w θ
  closing : Closing w.minus.big C β B
  pos : 0 < ρ
  sections : Sections w θ (2*ρ)
  vanishes : logSlope b θ B h = 0

namespace Root

lemma share (p : Root w θ B C β ρ h) : Shared b θ (normalWeight b θ) h :=
  normal_shared p.input p.reg

lemma central (p : Root w θ B C β ρ h) : 0 < centralHeight b θ h :=
  (central_properties p.input.1 p.reg).2.1

lemma small (p : Root w θ B C β ρ h) : centralHeight b θ h ≤ (1/100 : ℝ)^2 := by
  have h₁ : centralHeight b θ h < 2*b.top :=
    bounded_graph p.reg.toGood (p.input.1.graph p.reg.toGood) p.input.1.1.2 _
      (b.index_mem p.reg.pivot_mem)
  unfold Block.top at h₁
  linarith only [h₁,mul_le_mul b.κsmall b.small b.δpos.le (by norm_num)]

lemma pin (p : Root w θ B C β ρ h) (he : e=1 ∨ e = -1) :
    (half b θ h e).Pinned ρ := by
  have H := p.share.pinned p.reg p.input p.pos p.sections
  rcases he with rfl|rfl
  · exact H.1
  · exact H.2

lemma initial (p : Root w θ B C β ρ h) (he : e=1 ∨ e = -1) :
    (half b θ h e).J 0 = 1 :=
  (normal_deform p.input p.reg he).weighted_J (actual_start _ _ _)

lemma pole (p : Root w θ B C β ρ h) (hs : β ≤ slopeBound ρ 0) : 0 < d θ := by
  by_contra! hd
  exact (p.closing.nonpositive_pole p.reg p.pos p.sections hd hs _ p.input).ne p.vanishes

lemma closing_bound (p : Root w θ B C β ρ h) : |deriv (logD B) (exitHeight b θ h)| ≤ |C| := by
  have h₁ := p.closing.distortion _ (Ioo_subset_Icc_self p.input.2.2)
  linarith only [h₁,abs_nonneg (deriv (deriv (logD B)) (exitHeight b θ h)),le_abs_self C]

lemma score_sign (p : Root w θ B C β ρ h)
    (hs : (half b θ h 1).score 0+
      (half b θ h (-1)).score (deriv (logD B) (exitHeight b θ h)) < 0) :
    deriv (logSlope b θ B) h < 0 := by
  have H : 0 < scaleDeriv (normalWeight b θ) (logSlope b θ B) h := by
    rw [p.closing.scale_first p.reg p.input p.share,Run.closedFirst,minus_terminal]
    unfold half Run.score at hs
    rw [runAt_initial_U,show (runAt b θ (normalWeight b θ) 1 h).s.e = 1 from rfl,
      show (runAt b θ (normalWeight b θ) (-1) h).s.e = -1 from rfl,
      show (runAt b θ (normalWeight b θ) (-1) h).s.b =
        (runAt b θ (normalWeight b θ) 1 h).s.b from rfl] at hs
    linarith only [hs]
  exact neg_of_mul_pos_right H p.share.negative.le

lemma wide (p : Root w θ B C β ρ h) (he : e=1 ∨ e = -1)
    (hd : 0 ≤ d θ) (hm : 0 < m) (hm' : centralHeight b θ h = m^2)
    (hs : d θ ≤ m/100) (ha : a θ ≤ m^2)
    (hr : centralHeight b θ h+a θ = m*r) : (half b θ h e).Wide m r := by
  have v := p.pin he
  have hi : (half b θ h e).z 0 = m^2 := (runAt_initial _ _ _ _ _).trans hm'
  have hD : (half b θ h e).D 0 = m*r := by
    rw [v.D_zero,hi,← hm'];exact hr
  have hp := v.Dpos v.zero
  rw [hD] at hp
  have hl : m ≤ 1/100 := by nlinarith only [p.small,hm']
  exact ⟨v.toValid,hm,hl,pos_of_mul_pos_right hp hm.le,hi,hD,hd,hs,ha⟩

def threshold (ρ C : ℝ) := 400000*cost ρ C

theorem wide_sign (p : Root w θ B C β ρ h)
    (hd : 0 ≤ d θ) (hd' : d θ ≤ b.δ/2)
    (hm : 0 < m) (hm' : centralHeight b θ h = m^2)
    (hs : d θ ≤ m/100) (ha : a θ ≤ m^2)
    (hb : β ≤ slopeBound ρ (threshold ρ C/(1/1000))) :
    deriv (logSlope b θ B) h < 0 := by
  let r := (centralHeight b θ h+a θ)/m
  have hr : centralHeight b θ h+a θ = m*r := (mul_div_cancel₀ _ hm.ne').symm
  have h₁ := p.wide (Or.inl rfl) hd hm hm' hs ha hr
  have h₂ := p.wide (Or.inr rfl) hd hm hm' hs ha hr
  have hr' := h₁.rpos
  let n := √(m*r)
  have hn : 0 < n := sqrt_pos_of_pos (mul_pos hm hr')
  have he : n^2 = m*r := sq_sqrt (mul_pos hm hr').le
  have hc := cost_large p.pos C
  have H : 0 ≤ threshold ρ C := by unfold threshold;linarith
  have hu : threshold ρ C*n < d θ := by
    by_contra! ht
    apply (p.closing.slope_negative p.reg p.share p.input p.pos p.sections
      (div_nonneg H (by norm_num)) hn ?_ ?_ hb).ne p.vanishes
    · apply h₁.controlled H hn (by norm_num) ht
      intro t hx
      rw [he];linarith only [h₁.lower hx]
    · apply h₂.controlled H hn (by norm_num) ht
      intro t hx
      rw [he];linarith only [h₂.lower hx]
  have hl : r ≤ 2*n := by
    nlinarith only [mul_le_mul_of_nonneg_right h₁.width hr'.le,he,hr',hn]
  have hg : 200000*cost ρ C*r ≤ d θ := by
    unfold threshold at hu
    linarith only [hu,mul_le_mul_of_nonneg_left hl (show 0 ≤ cost ρ C by linarith)]
  have hy : r ≤ d θ := by linarith only [hg,mul_le_mul_of_nonneg_right hc hr'.le,hr']
  have hm₁ : r ≤ m/100 := hy.trans hs
  have hm₂ := (le_div_iff₀ hr').mpr hg
  apply p.score_sign
  exact add_neg
    ((p.pin (Or.inl rfl)).score_wide h₁ (p.initial (Or.inl rfl))
      (by rw [abs_zero];exact abs_nonneg _) hm₁
      ⟨hr'.le,(hy.trans hd').trans (side_length p.reg (Or.inl rfl)).1.le⟩ hm₂)
    ((p.pin (Or.inr rfl)).score_wide h₂ (p.initial (Or.inr rfl))
      p.closing_bound hm₁ ⟨hr'.le,(hy.trans hd').trans (side_length p.reg (Or.inr rfl)).1.le⟩ hm₂)

end Root

end I41.Count
