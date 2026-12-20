module

public import I41.Lower.Action

@[expose] public section

/-!
Section 6.1. Sign certificates for the actual action equation.
The four fixed rational probes use a strictly separating trial value,
so no rounded approximation to a root is part of the proof.
-/
noncomputable section
open Set Real Filter Topology
namespace I41.Lower

def trial (h d : ℝ) := h^2 - d*h^3

def regularized (h d : ℝ) :=
  -log (1+trial h d) - (2+3*h^2)*log d +
    (3+3*h^2)*log (1/2+d*h) - 3*h*(h*log h)

lemma trial_range {d : ℝ} (hd : 0 < d) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), trial h d ∈ Ioo 0 (h^2) := by
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show 0 < d⁻¹ by positivity)).filter_mono nhdsWithin_le_nhds] with h h₀ h₁
  change 0 < h at h₀
  have hd' : d*h < 1 := by
    have hf := mul_lt_mul_of_pos_left h₁ hd
    simpa [hd.ne'] using hf
  constructor
  · unfold trial
    rw [show h^2 - d*h^3 = h^2*(1-d*h) by ring]
    exact mul_pos (by positivity) (by linarith)
  · exact sub_lt_self _ (by positivity)

lemma regularized_eq {h d : ℝ} (hh : 0 < h) (hd : 0 < d) :
    regularized h d = action (h^2) (trial h d) := by
  have hp : 0 < 1/2+d*h := by positivity
  unfold regularized action
  rw [show h^2 - trial h d = d*h^3 by unfold trial; ring,
    show (3:ℝ)/2*h^2 - trial h d = (1/2+d*h)*h^2 by unfold trial; ring,
    log_mul hd.ne' (by positivity), log_mul hp.ne' (by positivity),
    log_pow,log_pow]
  norm_num
  ring

lemma regularized_cont (d : ℝ) : ContinuousAt (fun h => regularized h d) 0 := by
  have hc : ContinuousAt (fun h : ℝ => h * log h) 0 := Real.continuous_mul_log.continuousAt
  unfold regularized trial
  have h₁ : ContinuousAt (fun h : ℝ => log (1 + (h^2 - d*h^3))) 0 := by
    fun_prop (disch := norm_num)
  have h₂ : ContinuousAt (fun h : ℝ => log (1/2+d*h)) 0 := by
    fun_prop (disch := norm_num)
  exact ((h₁.neg.sub (by fun_prop)).add
    ((by fun_prop : ContinuousAt (fun h : ℝ => 3+3*h^2) 0).mul h₂)).sub
      ((by fun_prop : ContinuousAt (fun h : ℝ => 3*h) 0).mul hc)

lemma gap_limit {d r : ℝ} (hd : 0 < d) (hr : r ∈ Ioo 0 1) :
    Tendsto (fun h => action (h^2) (trial h d) - action (h^2) (-r)) (𝓝[>] 0)
      (𝓝 (log ((1-r)/(8*r*d^2)))) := by
  have hr₀ := hr.1
  have hr₁ : 0 < 1-r := sub_pos.mpr hr.2
  have hc : ContinuousAt (fun h : ℝ => action (h^2) (-r)) 0 := by
    unfold action
    fun_prop (disch := norm_num; linarith)
  have hv : regularized 0 d - action (0^2) (-r) = log ((1-r)/(8*r*d^2)) := by
    rw [log_div hr₁.ne' (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow,
      show log 8 = 3 * log 2 by
        rw [show (8:ℝ) = 2^3 by norm_num, log_pow]; norm_num]
    simp only [regularized, trial, action, zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_pow (by decide : (3:ℕ) ≠ 0), mul_zero, sub_zero, add_zero, log_one,
      zero_sub, neg_neg, zero_mul, one_div, log_inv, ← sub_eq_add_neg]
    push_cast
    ring
  rw [← hv]
  have h := ((regularized_cont d).sub hc).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact congrArg (fun z => z - action (x^2) (-r)) (regularized_eq hx hd)

def multiplier (h : ℝ) := 2*h^5
def offset (h : ℝ) := h^4/2 - 101/100*h^5
def modelAt (h r u : ℝ) := offset h - u^2/2 + multiplier h * (r^2/2)
def model (h r : ℝ) := modelAt h r (entry (h^2) r)

lemma trial_model (h d r : ℝ) :
    modelAt h r (trial h d) = h^5*(d+r^2-101/100-h*d^2/2) := by
  unfold modelAt trial multiplier offset
  ring

lemma model_decreases {h r u v : ℝ} (hu : 0 < u) (huv : u < v) :
    modelAt h r v < modelAt h r u := by
  unfold modelAt
  nlinarith [sq_lt_sq' (show -v < u by linarith) huv]

lemma probe_pos {d r : ℝ} (hr : r ∈ Ioo 0 1) (hd : 0 < d)
    (ha : 8*r*d^2 < 1-r) (hb : 101/100 < d+r^2) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < model h r := by
  have hden : 0 < 8*r*d^2 := by have := hr.1; positivity
  have hl := log_pos ((one_lt_div hden).mpr ha)
  have hv : ∀ᶠ h in 𝓝 (0:ℝ), 0 < d+r^2-101/100-h*d^2/2 :=
    (continuousAt_const.eventually_lt (by fun_prop :
        ContinuousAt (fun h : ℝ => d+r^2-101/100-h*d^2/2) 0) (by linarith))
  filter_upwards [self_mem_nhdsWithin, (gap_limit hd hr).eventually (lt_mem_nhds hl),
    trial_range hd, hv.filter_mono nhdsWithin_le_nhds] with h hh ha' ht hv'
  change 0 < h at hh
  have he : 0 < h^2 := by positivity
  have hs := entry_spec he hr
  have hlt : entry (h^2) r < trial h d :=
    ((action_right he).lt_iff_lt hs.1 ht).mp (hs.2.trans_lt (sub_pos.mp ha'))
  exact lt_trans ((trial_model h d r).symm ▸ (mul_pos (pow_pos hh 5) hv'))
    (model_decreases hs.1.1 hlt)

lemma probe_neg {d r : ℝ} (hr : r ∈ Ioo 0 1) (hd : 0 < d)
    (ha : 1-r < 8*r*d^2) (hb : d+r^2 < 101/100) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), model h r < 0 := by
  have hden : 0 < 8*r*d^2 := by have := hr.1; positivity
  have hl := log_neg (div_pos (sub_pos.mpr hr.2) hden) ((div_lt_one hden).mpr ha)
  filter_upwards [self_mem_nhdsWithin, (gap_limit hd hr).eventually (gt_mem_nhds hl),
    trial_range hd] with h hh ha' ht
  change 0 < h at hh
  have he : 0 < h^2 := by positivity
  have hs := entry_spec he hr
  have hlt : trial h d < entry (h^2) r :=
    ((action_right he).lt_iff_lt ht hs.1).mp ((sub_neg.mp ha').trans_eq hs.2.symm)
  refine (model_decreases ht.1 hlt).trans ?_
  rw [trial_model]
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith [show 0 < h*d^2 by positivity])

theorem four_probes :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < model h (1/20) ∧ model h (1/2) < 0 ∧
      0 < model h (49/50) ∧ model h (999/1000) < 0 := by
  refine (probe_pos (d := 6/5) ?_ ?_ ?_ ?_).and
    ((probe_neg (d := 1/2) ?_ ?_ ?_ ?_).and
      ((probe_pos (d := 1/20) ?_ ?_ ?_ ?_).and
        (probe_neg (d := 23/2000) ?_ ?_ ?_ ?_))) <;> norm_num [mem_Ioo]

end I41.Lower
