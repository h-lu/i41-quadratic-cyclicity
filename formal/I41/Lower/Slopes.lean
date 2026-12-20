module

public import I41.Lower.Windows
public import Mathlib.Analysis.Calculus.Deriv.Inverse

@[expose] public section

/-!
Uniform derivative separation on three rational windows of the exact
entry-exit model. These are C¹ estimates for the implicit action model.
-/
noncomputable section
open Set Real Filter Topology
namespace I41.Lower

lemma entry_deriv {e r : ℝ} (he : 0 < e) (hr : r ∈ Ioo 0 1) :
    HasDerivAt (entry e) (r * cubic e (entry e r) / (entry e r * cubic e (-r))) r := by
  have hu := (entry_spec he hr).1
  have hx : entry e r ∈ Ioo (-1) e := ⟨by linarith [hu.1],hu.2⟩
  have hy : -r ∈ Ioo (-1) e := ⟨by linarith [hr.2],by linarith [hr.1]⟩
  have hf := action_deriv he hx
  have hg : HasDerivAt (fun t => action e (-t)) _ r :=
    (action_deriv he hy).comp r (hasDerivAt_id' r).neg
  have hpos : 0 < factor e * rate e (entry e r) :=
    mul_pos (factor_pos he) (div_pos hu.1 (cubic_pos he hx))
  have heq : action e ∘ entry e =ᶠ[𝓝 r] (fun t => action e (-t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
    exact (entry_spec he hs).2
  apply (HasDerivAt.of_comp_left (entry_cont he hr) hf hg hpos.ne' heq).congr_deriv
  have h₁ := factor_pos he
  have h₂ := cubic_pos he hx
  have h₃ := cubic_pos he hy
  have h₄ := hu.1
  unfold rate
  field_simp

lemma model_deriv {h r : ℝ} (hh : 0 < h) (hr : r ∈ Ioo 0 1) :
    HasDerivAt (model h) (r * (2*h^5 - cubic (h^2) (entry (h^2) r) / cubic (h^2) (-r))) r := by
  have he : 0 < h^2 := by positivity
  have hu := (entry_spec he hr).1.1
  have hp := cubic_pos he (show -r ∈ Ioo (-1) (h^2) from
    ⟨by linarith [hr.2],by linarith [hr.1]⟩)
  have d := entry_deriv he hr
  apply ((((d.pow 2).div_const 2).const_sub (offset h)).add
    ((((hasDerivAt_id' r).pow 2).div_const 2).const_mul (multiplier h))).congr_deriv
  unfold multiplier
  field_simp
  ring

/-- Q in the scaling e=h² of (6.3). -/
def scaled (h r : ℝ) := model h r / h^5
def scaledCubic (h d : ℝ) := (1 + trial h d) * d * (1/2 + d*h)

lemma cubic_trial (h d : ℝ) :
    cubic (h^2) (trial h d) = h^5 * scaledCubic h d := by
  unfold cubic scaledCubic trial; ring

lemma scaled_deriv {h r : ℝ} (hh : 0 < h) (hr : r ∈ Ioo 0 1) :
    HasDerivAt (scaled h) (r*(2 - cubic (h^2) (entry (h^2) r) /
        h^5 / cubic (h^2) (-r))) r := by
  have hp := cubic_pos (by positivity : 0 < h^2) (show -r ∈ Ioo (-1) (h^2) from
    ⟨by linarith [hr.2],by linarith [hr.1,sq_nonneg h]⟩)
  apply ((model_deriv hh hr).div_const (h^5)).congr_deriv
  field_simp

lemma scaled_cont {h : ℝ} (hh : 0 < h) : ContinuousOn (scaled h) (Ioo 0 1) :=
  fun _ hr => (scaled_deriv hh hr).continuousAt.continuousWithinAt

lemma entry_lt_trial {r d : ℝ} (hr : r ∈ Ioo 0 1) (hd : 0 < d) (ha : 8*r*d^2 < 1-r) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), entry (h^2) r < trial h d := by
  have hden : 0 < 8*r*d^2 := by have := hr.1; positivity
  have hl := log_pos ((one_lt_div hden).mpr ha)
  filter_upwards [self_mem_nhdsWithin, (gap_limit hd hr).eventually (lt_mem_nhds hl),
    trial_range hd] with h hh ha' ht
  have he := pow_pos (show 0 < h from hh) 2
  have hs := entry_spec he hr
  exact ((action_right he).lt_iff_lt hs.1 ht).mp (hs.2.trans_lt (sub_pos.mp ha'))

lemma trial_lt_entry {r d : ℝ} (hr : r ∈ Ioo 0 1) (hd : 0 < d) (ha : 1-r < 8*r*d^2) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), trial h d < entry (h^2) r := by
  have hden : 0 < 8*r*d^2 := by have := hr.1; positivity
  have hl := log_neg (div_pos (sub_pos.mpr hr.2) hden) ((div_lt_one hden).mpr ha)
  filter_upwards [self_mem_nhdsWithin, (gap_limit hd hr).eventually (gt_mem_nhds hl),
    trial_range hd] with h hh ha' ht
  have he := pow_pos (show 0 < h from hh) 2
  have hs := entry_spec he hr
  exact ((action_right he).lt_iff_lt ht hs.1).mp ((sub_neg.mp ha').trans_eq hs.2.symm)

lemma cubic_lower {h d u : ℝ} (hh : 0 < h) (hd : 0 < d) (hu : 0 < u)
    (hlt : u < trial h d) : d/2 ≤ cubic (h^2) u / h^5 := by
  have h₁ : d*h^3 ≤ h^2 - u := by unfold trial at hlt; linarith
  have h₂ : h^2/2 ≤ 3/2*h^2-u := by linarith [show 0 < d*h^3 by positivity]
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = 1*(d*h^3)*(h^2/2) := by ring
    _ ≤ (1+u)*(h^2-u)*(3/2*h^2-u) := by
      exact mul_le_mul (mul_le_mul (by linarith) h₁ (by positivity) (by positivity))
        h₂ (by positivity) (mul_nonneg (by positivity) ((by positivity : 0 ≤ d*h^3).trans h₁))

lemma cubic_upper {h d u : ℝ} (hh : 0 < h) (hd : 0 < d) (hu : u ∈ Ioo 0 (h^2))
    (hlt : trial h d < u) :
    cubic (h^2) u / h^5 ≤ (1+h^2)*d*(1/2+d*h) := by
  have h₁ : h^2-u ≤ d*h^3 := by unfold trial at hlt; linarith
  have h₂ : 3/2*h^2-u ≤ h^2*(1/2+d*h) := by nlinarith [h₁]
  rw [div_le_iff₀ (by positivity)]
  calc
    cubic (h^2) u ≤ (1+h^2)*(d*h^3)*(h^2*(1/2+d*h)) := by
      have h₀ := hu.1
      exact mul_le_mul (mul_le_mul (by linarith [hu.2]) h₁ (by linarith [hu.2]) (by positivity))
        h₂ (by linarith [hu.2]) (by positivity)
    _ = _ := by ring

lemma descending_window {a b d : ℝ} (ha : 1/10 ≤ a) (hab : a < b) (hb : b < 1)
    (hd : 0 < d) (hbr : 8*b*d^2 < 1-b)
    (hm : 21/10 * ((1-a)*b*b) < d/2) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r ∈ Icc a b, deriv (scaled h) r ≤ -(1/100) := by
  have ha₀ : 0 < a := by linarith
  have hbc : b ∈ Ioo 0 1 := ⟨ha₀.trans hab,hb⟩
  have hcont : ContinuousAt
      (fun h : ℝ => 21/10*((1-a)*(h^2+b)*(3/2*h^2+b))) 0 := by fun_prop
  have hev := hcont.eventually_lt (continuousAt_const (y := d/2)) (by simpa using hm)
  filter_upwards [self_mem_nhdsWithin, entry_lt_trial hbc hd hbr,
    hev.filter_mono nhdsWithin_le_nhds] with h hh ht hh' r hr
  change 0 < h at hh
  have he : 0 < h^2 := by positivity
  have hrs : r ∈ Ioo 0 1 := ⟨ha₀.trans_le hr.1,hr.2.trans_lt hb⟩
  have hr₀ := hrs.1
  have hp := cubic_pos he (show -r ∈ Ioo (-1) (h^2) from
    ⟨by linarith [hrs.2],by linarith⟩)
  have hP : cubic (h^2) (-r) ≤ (1-a)*(h^2+b)*(3/2*h^2+b) := by
    have h₁ : 0 < 1-a := by linarith
    have hb₀ := hbc.1
    unfold cubic
    rw [sub_neg_eq_add, sub_neg_eq_add, ← sub_eq_add_neg]
    exact mul_le_mul (mul_le_mul (by linarith [hr.1]) (by linarith [hr.2])
      (by positivity) (by positivity)) (by linarith [hr.2]) (by positivity) (by positivity)
  have hlt := ((entry_mono he).monotoneOn hrs hbc hr.2).trans_lt ht
  have hq : 21/10 ≤ cubic (h^2) (entry (h^2) r) / h^5 / cubic (h^2) (-r) := by
    rw [le_div_iff₀ hp]
    exact (mul_le_mul_of_nonneg_left hP (by norm_num : (0:ℝ) ≤ 21/10)).trans
      (hh'.le.trans (cubic_lower hh hd (entry_spec he hrs).1.1 hlt))
  rw [(scaled_deriv hh hrs).deriv]
  nlinarith [mul_le_mul_of_nonneg_left hq hr₀.le,hr.1]

lemma ascending_window {a b d : ℝ} (ha : 1/10 ≤ a) (hab : a < b) (hb : b < 1)
    (hd : 0 < d) (hbr : 1-a < 8*a*d^2)
    (hm : d/2 < 19/10 * ((1-b)*a*a)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r ∈ Icc a b, 1/100 ≤ deriv (scaled h) r := by
  have ha₀ : 0 < a := by linarith
  have hac : a ∈ Ioo 0 1 := ⟨ha₀,hab.trans hb⟩
  have hcont : ContinuousAt (fun h : ℝ => (1+h^2)*d*(1/2+d*h)) 0 := by fun_prop
  have hev := hcont.eventually_lt (continuousAt_const (y := 19/10 * ((1-b)*a*a)))
    (by norm_num; linarith)
  filter_upwards [self_mem_nhdsWithin, trial_lt_entry hac hd hbr,
    hev.filter_mono nhdsWithin_le_nhds] with h hh ht hh' r hr
  change 0 < h at hh
  have he : 0 < h^2 := by positivity
  have hrs : r ∈ Ioo 0 1 := ⟨ha₀.trans_le hr.1,hr.2.trans_lt hb⟩
  have hr₀ := hrs.1
  have hp := cubic_pos he (show -r ∈ Ioo (-1) (h^2) from
    ⟨by linarith [hrs.2],by linarith⟩)
  have hP : (1-b)*a*a ≤ cubic (h^2) (-r) := by
    have h₁ : 0 < 1-r := sub_pos.mpr hrs.2
    unfold cubic
    rw [sub_neg_eq_add, sub_neg_eq_add, ← sub_eq_add_neg]
    exact mul_le_mul (mul_le_mul (by linarith [hr.2]) (by linarith [hr.1])
      (by positivity) h₁.le) (by linarith [hr.1]) (by positivity) (by positivity)
  have hlt := ht.trans_le ((entry_mono he).monotoneOn hac hrs hr.1)
  have hq : cubic (h^2) (entry (h^2) r) / h^5 / cubic (h^2) (-r) ≤ 19/10 := by
    rw [div_le_iff₀ hp]
    exact (cubic_upper hh hd (entry_spec he hrs).1 hlt).trans
      (hh'.le.trans (mul_le_mul_of_nonneg_left hP (by norm_num)))
  rw [(scaled_deriv hh hrs).deriv]
  nlinarith [mul_le_mul_of_nonneg_left hq hr₀.le,hr.1]

end I41.Lower
