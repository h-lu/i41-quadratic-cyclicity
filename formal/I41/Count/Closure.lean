module

public import I41.Count.Rolle
public import I41.Circuit.Interval

@[expose] public section

/-! Exact statement of v4 Proposition 3.1. The first implication proved
here transfers the logarithmic count to the displacement on the full W. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
open Circuit

def logD (B : ℝ → ℝ) (x : ℝ) := log (deriv B x)

/-- The map is smooth on a neighbourhood. The pointwise inequalities
are only needed on the enlarged closed interval. -/
structure Closing (K : Set ℝ) (C β : ℝ) (B : ℝ → ℝ) : Prop where
  smooth : ∃ U, IsOpen U ∧ K ⊆ U ∧ ContDiffOn ℝ 3 B U
  slope : ∀ x ∈ K, 0 < deriv B x ∧ deriv B x ≤ β
  distortion : ∀ x ∈ K, |deriv (logD B) x| + |deriv (deriv (logD B)) x| ≤ C

def logSlope (b : Block) (θ : Params) (B : ℝ → ℝ) (h : ℝ) :=
  log (deriv B (exitHeight b θ h)*deriv (exitHeight b θ) h)

def delta (b : Block) (θ : Params) (B : ℝ → ℝ) (h : ℝ) :=
  h-B (exitHeight b θ h)

def Proposition31 {b : Block} (k : Windows b) : Prop :=
  ∀ C : ℝ, ∃ r > 0, ∃ β > 0, ∀ θ : Params, ‖θ-Circuit.center‖ < r →
    ∀ B : ℝ → ℝ, Closing k.minus.big C β B →
    AtMost (W k θ) (logSlope b θ B) 2 ∧ AtMost (W k θ) (delta b θ B) 3

variable {b : Block} {k : Windows b} {θ : Params} {B : ℝ → ℝ} {C β h : ℝ}

lemma Closing.at_exit (p : Closing k.minus.big C β B) (hh : h ∈ W k θ) :
    ContDiffAt ℝ 3 B (exitHeight b θ h) ∧
    0 < deriv B (exitHeight b θ h) ∧ deriv B (exitHeight b θ h) ≤ β := by
  have hx := Ioo_subset_Icc_self hh.2.2
  obtain ⟨U,ho,hs,hb⟩ := p.smooth
  exact ⟨hb.contDiffAt (ho.mem_nhds (hs hx)),p.slope _ hx⟩

lemma Closing.log_smooth (p : Closing k.minus.big C β B) (g : Good b θ)
    (hh : h ∈ W k θ) : ContDiffAt ℝ 2 (logSlope b θ B) h := by
  obtain ⟨hB,h₁,_⟩ := p.at_exit hh
  have hT : ContDiffAt ℝ 3 (exitHeight b θ) h := (hh.1.exit_smooth g).of_le (by simp)
  have hb' : ContDiffAt ℝ 2 (deriv B) (exitHeight b θ h) := hB.derivWithin (by norm_num)
  have ht' : ContDiffAt ℝ 2 (deriv (exitHeight b θ)) h := hT.derivWithin (by norm_num)
  exact (((hb'.comp h (hT.of_le (by norm_num))).mul ht')).log
    (mul_pos h₁ (hh.1.exit_deriv_pos g)).ne'

lemma Closing.delta_smooth (p : Closing k.minus.big C β B) (g : Good b θ)
    (hh : h ∈ W k θ) : ContDiffAt ℝ 3 (delta b θ B) h :=
  contDiffAt_id.sub ((p.at_exit hh).1.comp h ((hh.1.exit_smooth g).of_le (by simp)))

lemma Closing.delta_deriv (p : Closing k.minus.big C β B) (g : Good b θ)
    (hh : h ∈ W k θ) : HasDerivAt (delta b θ B) (1-exp (logSlope b θ B h)) h := by
  obtain ⟨hB,h₁,_⟩ := p.at_exit hh
  have hT := (hh.1.exit_smooth g).differentiableAt (by simp)
  rw [logSlope,exp_log (mul_pos h₁ (hh.1.exit_deriv_pos g))]
  exact (hasDerivAt_id' h).sub (((hB.differentiableAt (by norm_num)).hasDerivAt).comp h
    hT.hasDerivAt)

lemma Closing.slope_large (p : Closing k.minus.big C β B) (g : Good b θ)
    (hh : h ∈ W k θ) (hz : logSlope b θ B h = 0) :
    1 ≤ β * deriv (exitHeight b θ) h := by
  have ht := hh.1.exit_deriv_pos g
  obtain ⟨_,h₁,h₂⟩ := p.at_exit hh
  have he := congrArg exp hz
  rw [logSlope,exp_log (mul_pos h₁ ht),exp_zero] at he
  exact he.ge.trans (mul_le_mul_of_nonneg_right h₂ ht.le)

lemma jets_log {F L : ℝ → ℝ} {x : ℝ} (hL : ContDiffAt ℝ 2 L x)
    (hF : F =ᶠ[𝓝 x] fun y => 1-exp (L y)) {m : ℕ} (hm : m ≤ 3)
    (hj : Jets F x m) : Jets L x m := by
  intro i hi
  have h₀ : F x = 0 := by simpa using hj 0 (by omega)
  rw [hF.eq_of_nhds,sub_eq_zero] at h₀
  have hz : L x = 0 := (exp_eq_one_iff _).mp h₀.symm
  by_cases hi₀ : i = 0
  · simpa [hi₀]
  have hF' : deriv F =ᶠ[𝓝 x] fun y => -(exp (L y)*deriv L y) := by
    apply hF.deriv.trans
    filter_upwards [hL.eventually (by simp)] with y hy
    exact (((hy.differentiableAt (by norm_num)).hasDerivAt.exp).const_sub 1).deriv
  have h₁ : deriv F x = 0 := by simpa using hj 1 (by omega)
  have hd : deriv L x = 0 := by simpa [hF'.eq_of_nhds,hz] using h₁
  by_cases hi₁ : i = 1
  · simpa [hi₁]
  have hdl : ContDiffAt ℝ 1 (deriv L) x := hL.derivWithin (by norm_num)
  have h₂ : deriv (deriv F) x = 0 := by
    simpa only [show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero] using hj 2 (by omega)
  have hh' := (((hL.differentiableAt (by norm_num)).hasDerivAt.exp).mul
    (hdl.differentiableAt one_ne_zero).hasDerivAt).neg
  have he : deriv (deriv F) x = _ := hF'.deriv_eq.trans hh'.deriv
  rw [he] at h₂
  rw [show i = 1+1 by omega,iteratedDeriv_succ,iteratedDeriv_one]
  simpa [hz,hd] using h₂

theorem Closing.displacement_count (p : Closing k.minus.big C β B) (g : Good b θ)
    (hc : AtMost (W k θ) (logSlope b θ B) 2) : AtMost (W k θ) (delta b θ B) 3 := by
  apply AtMost.rolle (n := 2) _ (W_interval k g)
    (fun _ hx => (p.delta_smooth g hx).continuousAt.continuousWithinAt)
  apply hc.transfer
  intro x hx m hm hj
  have he : deriv (delta b θ B) =ᶠ[𝓝 x] fun y => 1-exp (logSlope b θ B y) :=
    (eventually_mem_set.mpr ((W_open k g).mem_nhds hx)).mono fun _ hy =>
      (p.delta_deriv g hy).deriv
  exact jets_log (p.log_smooth g hx) he hm hj


end I41.Count
