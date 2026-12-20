module

public import I41.Count.Drift

@[expose] public section

/-! Initial bounds for the two error terms at t = 20m. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
set_option maxRecDepth 4096

namespace Run

def scaleG (u : Run) (t : ℝ) := u.s.L t*u.z t/t^2
def scaleQ (u : Run) (t : ℝ) := u.s.L t*u.V t*u.z t/t^4

namespace Layer
variable {u : Run} {m y t x : ℝ}

lemma mid_D (p : u.Layer m y) (ht : t ∈ Icc 0 x) (hx : x ≤ 20*m) :
    x^2/800 ≤ u.D t := by
  have hv := ht.2.trans hx
  have hs := subspan p.zero p.middle (show t ∈ Icc 0 (20*m) from ⟨ht.1,hv⟩)
  have hd := p.D_early hs (hv.trans (mul_le_mul_of_nonneg_right large_reachFactor p.mpos.le))
  linarith only [hd,pow_le_pow_left₀ (ht.1.trans ht.2) hx 2]

lemma drift_mid (p : u.Layer m y) (ht : t ∈ Icc 0 x) (hx : 0 < x) (hc : x ≤ 20*m) :
    |u.drift t| ≤ 10^7*u.scaleG x/x := by
  have hs := subspan p.zero p.middle (show x ∈ Icc 0 (20*m) from ⟨hx.le,hc⟩)
  have hv := subspan p.zero hs ht
  have hl := Arm.L_pos p.pole hx
  have hz := p.zpos hs
  have hj : |u.s.j t| ≤ 4*(u.s.L x*x) := by
    rw [u.s.L_factor hx]
    linarith only [p.ok.j_abs p.pole hv,pow_le_pow_left₀ ht.1 ht.2 2,p.pole]
  have h₁ := mul_le_mul hj (p.z_back hs hv ht.2) (p.zpos hv).le
    (show 0 ≤ 4*(u.s.L x*x) by positivity)
  have h₂ := mul_le_mul h₁ (p.J_le hv) (p.Jpos _ hv).le
    (show 0 ≤ 4*(u.s.L x*x)*(2*u.z x) by positivity)
  have h₃ := pow_le_pow_left₀ (show 0 ≤ x^2/800 by positivity) (p.mid_D ht hc) 2
  rw [drift,abs_div,abs_mul,abs_mul,abs_of_pos (p.zpos hv),abs_of_pos (p.Jpos _ hv),
    abs_of_nonneg (sq_nonneg (u.D t))]
  have hd := p.Dpos hv
  unfold scaleG
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h₂ (pow_nonneg hx.le 3),
    mul_le_mul_of_nonneg_left h₃ (mul_pos hl hz).le,
    mul_pos (mul_pos hl hz) (pow_pos hx 4)]

lemma mid_variation (p : u.Layer m y) (hx : 0 < x) (hc : x ≤ 20*m) :
    |u.U x| ≤ 10^7*u.scaleG x ∧ |u.B x| ≤ 10^8*u.scaleG x := by
  have hs := subspan p.zero p.middle (show x ∈ Icc 0 (20*m) from ⟨hx.le,hc⟩)
  have H : |u.U x-u.U 0| ≤ 10^7*u.scaleG x/x*(x-0) := by
    apply abs_rate hx.le (p.Ucont.mono (subspan p.zero hs))
    intro t ht
    exact ⟨_,p.U' t (inside p.zero hs ht),p.drift_mid (Ioo_subset_Icc_self ht) hx hc⟩
  have K : |u.B x-u.B 0| ≤ 10^8*u.scaleG x/x*(x-0) := by
    apply abs_rate hx.le (p.Bcont.mono (subspan p.zero hs))
    intro t ht
    refine ⟨_,p.B' t (inside p.zero hs ht),?_⟩
    have h₁ := p.drift_mid (Ioo_subset_Icc_self ht) hx hc
    have h₂ := p.rate_bound (show t ∈ Icc 0 y from ⟨ht.1.le,(ht.2.le.trans hc).trans p.mid⟩)
    rw [abs_mul]
    refine (mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)).trans ?_
    exact le_of_eq (by ring)
  rw [p.initialU,sub_zero,sub_zero,div_mul_cancel₀ _ hx.ne'] at H
  rw [p.initialB,sub_zero,sub_zero,div_mul_cancel₀ _ hx.ne'] at K
  exact ⟨H,K⟩

lemma mid_V (p : u.Layer m y) (hx : 0 < x) (hc : x ≤ 20*m) :
    x^2/1600 ≤ u.V x := by
  have h₀ : x ∈ Icc 0 y := ⟨hx.le,hc.trans p.mid⟩
  have hs := p.inner h₀
  have hm := hc.trans (mul_le_mul_of_nonneg_right large_reachFactor p.mpos.le)
  have hv := (abs_le.mp (p.V_close h₀)).1
  have hz := p.z_early hs hm
  unfold level at hz
  linarith only [hv,hz,(abs_le.mp (p.A_early hs hm)).1,
    mul_le_mul_of_nonneg_right p.small (p.zpos hs).le,pow_le_pow_left₀ hx.le hc 2,sq_nonneg m]

lemma mid_shape (p : u.Layer m y) (hx : 0 < x) (hc : x ≤ 20*m) :
    u.F x ≤ 1600*(u.z x/x^2) ∧ u.z x/u.D x ≤ 800*(u.z x/x^2) := by
  have h₀ : x ∈ Icc 0 y := ⟨hx.le,hc.trans p.mid⟩
  have hs := p.inner h₀
  have h := p.mid_D (right_mem_Icc.mpr hx.le) hc
  constructor
  · rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hx)]
    linarith only [p.F_bound h₀,mul_le_mul_of_nonneg_left h (p.F_nonneg hs)]
  · rw [← mul_div_assoc,div_le_div_iff₀ (p.Dpos hs) (sq_pos_of_pos hx)]
    linarith only [mul_le_mul_of_nonneg_left h (p.zpos hs).le]

end Layer
end Run

namespace Run.Layer
variable {u : Run} {m y x : ℝ}

lemma scaleG_pos (p : u.Layer m y) (hs : x ∈ u.s.I) (hx : 0 < x) : 0 < u.scaleG x :=
  div_pos (mul_pos (Arm.L_pos p.pole hx) (p.zpos hs)) (sq_pos_of_pos hx)

lemma scaleQ_pos (p : u.Layer m y) (hs : x ∈ u.s.I) (hx : 0 < x) : 0 < u.scaleQ x :=
  div_pos (mul_pos (mul_pos (Arm.L_pos p.pole hx) (p.Vpos hs)) (p.zpos hs)) (pow_pos hx 4)

lemma mid_gap (p : u.Layer m y) (hx : 0 < x) (hc : x ≤ 20*m) :
    |u.gap x| ≤ 10^8*u.scaleG x := by
  have hs := p.inner (show x ∈ Icc 0 y from ⟨hx.le,hc.trans p.mid⟩)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (p.F_nonneg hs)]
  have h := mul_le_mul (p.ok.l_bound p.pole hs hx) (p.mid_shape hx hc).1
    (p.F_nonneg hs) (mul_nonneg (by norm_num) (Arm.L_pos p.pole hx).le)
  have he : u.scaleG x = u.s.L x*(u.z x/x^2) := mul_div_assoc _ _ _
  linarith only [h,he,(p.mid_variation hx hc).1,p.scaleG_pos hs hx]

lemma mid_J₁ (p : u.Layer m y) (hx : 0 < x) (hc : x ≤ 20*m) (hm : m ≤ x) :
    |u.J₁ x| ≤ 2*10^7*(u.z x/x^2) := by
  have hs := p.inner (show x ∈ Icc 0 y from ⟨hx.le,hc.trans p.mid⟩)
  have hl : u.s.L x ≤ 1 := by linarith only [p.L_upper hm (hc.trans p.mid),p.small]
  have hz := div_pos (p.zpos hs) (sq_pos_of_pos hx)
  have hu := (p.mid_variation hx hc).1
  rw [scaleG,mul_div_assoc] at hu
  have h₁ := p.J₁_abs hs (p.F_nonneg hs)
  have hb : |u.s.b| ≤ 1 := by linarith only [p.ok.short_b]
  have h₂ := mul_le_mul hb (p.mid_shape hx hc).1 (p.F_nonneg hs) zero_le_one
  have h₃ := mul_le_mul (p.mid_shape hx hc).2 (p.J_le hs) (p.Jpos _ hs).le
    (mul_nonneg (by norm_num) hz.le)
  refine h₁.trans ?_
  have h₄ : |u.U x| + |u.s.b| *u.F x+u.z x/u.D x*u.J x ≤ 2*10^7*(u.z x/x^2) := by
    linarith only [hu,h₂,h₃,mul_le_mul_of_nonneg_right hl hz.le,hz]
  exact (mul_le_mul (p.J_le hs) h₄
      (by have := p.F_nonneg hs;have := p.zpos hs; have := p.Dpos hs;have := p.Jpos _ hs; positivity)
      zero_le_one).trans (by rw [one_mul])

lemma mid_error (p : u.Layer m y) (hx : 0 < x) (hc : x ≤ 20*m) (hm : m ≤ x) :
    |u.error x| ≤ 10^14*u.scaleQ x := by
  have hs := p.inner (show x ∈ Icc 0 y from ⟨hx.le,hc.trans p.mid⟩)
  have hl := Arm.L_pos p.pole hx
  have hz := p.zpos hs
  have h₁ := mul_le_mul (p.ok.l_bound p.pole hs hx) (p.mid_J₁ hx hc hm)
    (abs_nonneg _) (mul_nonneg (by norm_num) hl.le)
  have h₂ : |u.s.H x*u.V x*u.F x| ≤ 16000*u.scaleQ x := by
    rw [abs_mul,abs_mul,abs_of_pos (p.Vpos hs),abs_of_nonneg (p.F_nonneg hs)]
    have hH : |u.s.H x| ≤ 10*u.s.L x/x^2 :=
      (le_div_iff₀ (sq_pos_of_pos hx)).mpr (p.ok.H_bound p.pole hs hx)
    have H := mul_le_mul (mul_le_mul_of_nonneg_right hH (p.Vpos hs).le) (p.mid_shape hx hc).1
      (p.F_nonneg hs) (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hl.le)
        (sq_nonneg _)) (p.Vpos hs).le)
    refine H.trans (le_of_eq ?_)
    unfold scaleQ
    field_simp
    ring
  have h₃ : u.scaleG x ≤ 1600*u.scaleQ x := by
    unfold scaleG scaleQ
    field_simp
    linarith only [p.mid_V hx hc]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul]
  have he : u.scaleG x = u.s.L x*(u.z x/x^2) := mul_div_assoc _ _ _
  linarith only [h₁,h₂,h₃,he,(p.mid_variation hx hc).2,p.scaleQ_pos hs hx]

end Run.Layer

end I41.Count
