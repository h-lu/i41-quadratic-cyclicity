module

public import I41.Count.Initial

@[expose] public section

/-! Both comparison functions grow fast enough on the interval from
20m to first contact. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
set_option maxRecDepth 4096

namespace Run
variable (u : Run) (t : ℝ)
def growthG := (1-u.s.d/t^2)/u.s.L t-2/t+u.s.k t+u.s.f t/u.D t
def growthQ := (1-u.s.d/t^2)/u.s.L t-4/t+2*u.s.k t+
  (u.s.f t+(u.s.f t*u.s.b+u.s.j t))/u.D t

namespace Layer
variable {u : Run} {m y t : ℝ}

lemma scaleG_diff (p : u.Layer m y) (ht : t ∈ interior u.s.I) :
    HasDerivAt u.scaleG (u.scaleG t*u.growthG t) t := by
  have hx : 0 < t := (show t ∈ Ioo 0 u.s.T by rwa [← interior_Icc]).1
  have hL := Arm.L_pos p.pole hx
  have hD := p.Dpos (interior_subset ht)
  refine (((u.s.L_diff hx).mul (p.z' ht)).div ((hasDerivAt_id' t).pow 2)
    (sq_pos_of_pos hx).ne').congr_deriv ?_
  simp only [scaleG,growthG,Pi.pow_apply,Pi.mul_apply]
  field_simp
  ring

lemma scaleQ_diff (p : u.Layer m y) (ht : t ∈ interior u.s.I) :
    HasDerivAt u.scaleQ (u.scaleQ t*u.growthQ t) t := by
  have hx : 0 < t := (show t ∈ Ioo 0 u.s.T by rwa [← interior_Icc]).1
  have hL := Arm.L_pos p.pole hx
  have hD := p.Dpos (interior_subset ht)
  refine ((((u.s.L_diff hx).mul (p.V' ht)).mul (p.z' ht)).div ((hasDerivAt_id' t).pow 4)
    (pow_pos hx 4).ne').congr_deriv ?_
  simp only [scaleQ,growthQ,Pi.pow_apply,Pi.mul_apply]
  field_simp
  ring

lemma L_lower (p : u.Layer m y) (ht : 0 < t) :
    -(1/t) ≤ (1-u.s.d/t^2)/u.s.L t := by
  have hl := Arm.L_pos p.pole ht
  rw [le_div_iff₀ hl,Arm.L]
  field_simp
  nlinarith [sq_nonneg t]

end Layer

namespace Hit
variable {u : Run} {m y t x : ℝ}

lemma mid_pos (p : u.Hit m y x) (ht : t ∈ Icc (20*m) x) : 0 < t :=
  (mul_pos (by norm_num) p.mpos).trans_le ht.1
lemma mid_m (p : u.Hit m y x) (ht : t ∈ Icc (20*m) x) : m ≤ t :=
  le_trans (by linarith only [p.mpos] : m ≤ 20*m) ht.1

lemma mid_force (p : u.Hit m y x) (ht : t ∈ Icc (20*m) x) :
    9/10*t ≤ u.s.f t+(u.s.f t*u.s.b+u.s.j t) := by
  have hs := p.in_span ht
  have hF := p.force_inner (p.in_mid ht) (p.mid_m ht) le_rfl
  linarith only [(p.ok.f_bounds hs).1,(abs_le.mp hF).1,
    mul_le_mul_of_nonneg_right p.small hs.1,hs.1]

lemma mid_basic (p : u.Hit m y x) (ht : t ∈ Icc (20*m) x) :
    t/(2*u.D t) ≤ -(1/t)-4/t-4+(9/10*t)/u.D t := by
  have hp := p.mid_pos ht
  have hs := p.in_span ht
  have hd := p.Dpos hs
  field_simp
  linarith only [p.D_small ht,mul_le_mul_of_nonneg_right (p.ok.small hs) hd.le,sq_nonneg t]

lemma G_lower (p : u.Hit m y x) (ht : t ∈ Icc (20*m) x) :
    t/(2*u.D t) ≤ u.growthG t := by
  have hs := p.in_span ht
  have hf : 9/10*t ≤ u.s.f t := by linarith only [(p.ok.f_bounds hs).1,hs.1]
  unfold growthG
  linarith only [p.mid_basic ht,p.L_lower (p.mid_pos ht),
    div_le_div_of_nonneg_right hf (p.Dpos hs).le,(abs_lt.mp (p.ok.k_bound _ hs)).1,
    div_le_div_of_nonneg_right (show (2:ℝ) ≤ 4 by norm_num) hs.1]

lemma Q_lower (p : u.Hit m y x) (ht : t ∈ Icc (20*m) x) :
    t/(2*u.D t) ≤ u.growthQ t := by
  have hs := p.in_span ht
  unfold growthQ
  linarith only [p.mid_basic ht,p.L_lower (p.mid_pos ht),
    div_le_div_of_nonneg_right (p.mid_force ht) (p.Dpos hs).le,(abs_lt.mp (p.ok.k_bound _ hs)).1]

end Hit
end Run

lemma advance_bound {f g : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (ha : |f a| ≤ C*g a)
    (hd : ∀ x ∈ Ioo a b, ∃ u v, HasDerivAt f u x ∧ HasDerivAt g v x ∧ |u| ≤ C*v) :
    |f b| ≤ C*g b := by
  have h : |f b-f a| ≤ C*g b-C*g a := by
    apply compare_abs hab hf (continuousOn_const.mul hg)
    intro x hx
    obtain ⟨u,v,h₁,h₂,h₃⟩ := hd _ hx
    exact ⟨_,_,h₁,h₂.const_mul C,h₃⟩
  have h₁ := abs_add_le (f b-f a) (f a)
  rw [sub_add_cancel] at h₁
  linarith only [h₁,ha,h]

namespace Run.Hit
variable {u : Run} {m y t x : ℝ}

lemma scales (p : u.Hit m y x) :
    ContinuousOn u.scaleG (Icc (20*m) x) ∧ ContinuousOn u.scaleQ (Icc (20*m) x) := by
  have hL : ContinuousOn u.s.L (Icc (20*m) x) :=
    fun _ ht => (u.s.L_diff (p.mid_pos ht)).continuousAt.continuousWithinAt
  have hz := p.zcont.mono (subspan p.middle p.at_hit)
  have hv := p.Vcont.mono (subspan p.middle p.at_hit)
  exact ⟨(hL.mul hz).div (continuousOn_id.pow 2) (fun _ ht => (sq_pos_of_pos (p.mid_pos ht)).ne'),
    ((hL.mul hv).mul hz).div (continuousOn_id.pow 4)
      (fun _ ht => (pow_pos (p.mid_pos ht) 4).ne')⟩

lemma gap_rate (p : u.Hit m y x) (ht : t ∈ Icc (20*m) x) :
    |-(u.s.l₁ t*u.F t)| ≤ 10^8*(u.scaleG t*u.growthG t) := by
  have hs := p.in_span ht
  have hp := p.mid_pos ht
  have hd := p.Dpos hs
  have hl := Arm.L_pos p.pole hp
  have hz := p.zpos hs
  have hg := p.scaleG_pos hs hp
  have h₁ : |u.s.l₁ t| ≤ 4*u.s.L t/t :=
    (le_div_iff₀ hp).mpr (p.ok.l₁_bound p.pole hs hp)
  have h₂ : u.F t ≤ 2*u.z t/u.D t := (le_div_iff₀ hd).mpr (p.F_bound (p.in_mid ht))
  rw [abs_neg,abs_mul,abs_of_nonneg (p.F_nonneg hs)]
  refine (mul_le_mul h₁ h₂ (p.F_nonneg hs) (by positivity)).trans ?_
  have he : 4*u.s.L t/t*(2*u.z t/u.D t) = 16*(u.scaleG t*(t/(2*u.D t))) := by
    unfold scaleG; field_simp; ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (p.G_lower ht) hg.le,
    mul_pos hg (show 0 < t/(2*u.D t) by positivity)]

lemma gap_bound (p : u.Hit m y x) (ht : t ∈ Icc (20*m) x) :
    |u.gap t| ≤ 10^8*u.scaleG t := by
  have h₀ := mul_pos (by norm_num : (0:ℝ) < 20) p.mpos
  have hs := p.in_span ht
  refine advance_bound ht.1 (p.gap_cont p.middle hs h₀)
    (p.scales.1.mono (Icc_subset_Icc le_rfl ht.2)) (p.mid_gap h₀ le_rfl) ?_
  intro v hv
  have hi := inside p.middle hs hv
  exact ⟨_,_,p.gap' hi,p.scaleG_diff hi,p.gap_rate ⟨hv.1.le,hv.2.le.trans ht.2⟩⟩

lemma error_rate (p : u.Hit m y x) (ht : t ∈ Icc (20*m) x) :
    |-(u.s.H₁ t+u.s.k t*u.s.H t)*u.V t*u.F t+u.s.l₁ t*u.J t*u.gap t| ≤
      10^14*(u.scaleQ t*u.growthQ t) := by
  have hs := p.in_span ht
  have hp := p.mid_pos ht
  have hd := p.Dpos hs
  have hl := Arm.L_pos p.pole hp
  have hz := p.zpos hs
  have hv := p.Vpos hs
  have hj := p.Jpos _ hs
  have hg := p.scaleQ_pos hs hp
  have hL : u.s.L t ≤ 1 := by
    linarith only [p.L_upper (p.mid_m ht) (p.in_mid ht).2,p.small]
  have h₁ : |u.s.H₁ t+u.s.k t*u.s.H t| ≤ 200*u.s.L t/t^3 :=
    (le_div_iff₀ (pow_pos hp 3)).mpr (p.ok.H_total p.pole hs hp)
  have h₂ : u.F t ≤ 2*u.z t/u.D t := (le_div_iff₀ hd).mpr (p.F_bound (p.in_mid ht))
  have h₃ : |u.s.l₁ t| ≤ 4*u.s.L t/t :=
    (le_div_iff₀ hp).mpr (p.ok.l₁_bound p.pole hs hp)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_neg,abs_of_pos hv,abs_of_nonneg (p.F_nonneg hs),
    abs_mul,abs_mul,abs_of_pos hj]
  refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right h₁ hv.le) h₂
    (p.F_nonneg hs) (by positivity)) (mul_le_mul (mul_le_mul_of_nonneg_right h₃ hj.le)
      (p.gap_bound ht) (abs_nonneg _) (by positivity))).trans ?_
  have he : 200*u.s.L t/t^3*u.V t*(2*u.z t/u.D t) =
      800*(u.scaleQ t*(t/(2*u.D t))) := by unfold scaleQ;field_simp;ring
  have he' : 4*u.s.L t/t*u.J t*(10^8*u.scaleG t) =
      8*10^8*u.s.L t*(u.scaleQ t*(t/(2*u.D t))) := by
    unfold scaleQ scaleG V;field_simp;ring
  rw [he,he']
  have h₄ := mul_pos hg (show 0 < t/(2*u.D t) by positivity)
  linarith only [mul_le_mul_of_nonneg_left (p.Q_lower ht) hg.le,
    mul_le_mul_of_nonneg_right hL h₄.le,h₄]

lemma error_bound (p : u.Hit m y x) :
    |u.error x| ≤ 10^14*u.scaleQ x := by
  have h₀ := mul_pos (by norm_num : (0:ℝ) < 20) p.mpos
  refine advance_bound p.middle_le (p.error_cont p.middle p.at_hit h₀)
    p.scales.2 (p.mid_error h₀ le_rfl (by linarith only [p.mpos])) ?_
  intro v hv
  have hi := inside p.middle p.at_hit hv
  exact ⟨_,_,p.error' hi,p.scaleQ_diff hi,p.error_rate (Ioo_subset_Icc_self hv)⟩

end Run.Hit

end I41.Count
