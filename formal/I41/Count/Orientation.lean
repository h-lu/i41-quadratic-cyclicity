module

public import I41.Count.Closure

@[expose] public section

/-! Two elementary consequences of the weighted definition. Negative
derivative at every zero suffices for one simple zero. A nonvanishing
derivative of a rescaled derivative on the spans of pairs suffices for two. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
open Circuit

variable {W : Set ℝ} {f r : ℝ → ℝ} {x y : ℝ}

lemma Jets.zero {m : ℕ} (p : Jets f x m) (hm : 1 ≤ m) : f x = 0 := by
  simpa using p 0 hm

lemma Jets.one {m : ℕ} (p : Jets f x m) (hm : 1 < m) : deriv f x = 0 := by
  simpa using p 1 hm

lemma no_zeros (h : ∀ x ∈ W, f x ≠ 0) : AtMost W f 0 := by
  intro S w hmem hw
  rw [show S = ∅ from Finset.eq_empty_of_forall_notMem
    (fun x hx => h x (hmem x hx) ((hw x hx).2.zero (hw x hx).1))]
  simp

lemma down_unique (hW : OrdConnected W) (hc : ∀ t ∈ W, ContDiffAt ℝ 1 f t)
    (hd : ∀ t ∈ W, f t = 0 → deriv f t < 0)
    (hx : x ∈ W) (hy : y ∈ W) (hxy : x ≤ y) (fx : f x = 0) (fy : f y = 0) : x = y := by
  let A := fun t => -max (deriv f t + |f t|) 0 / f t
  have ha : ∀ t ∈ W, ContinuousAt A t := by
    intro t ht
    have h₁ : ContinuousAt (fun u => deriv f u + |f u|) t :=
      ((hc _ ht).derivWithin (m := 0) (by simp)).continuousAt.add (hc _ ht).continuousAt.abs
    by_cases h : f t = 0
    · have h₂ : deriv f t + |f t| < 0 := by simpa [h] using hd t ht h
      have hz : A =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [h₁.tendsto.eventually_lt_const h₂] with u hu
        simp only [A,max_eq_right (le_of_lt hu),neg_zero,zero_div]
      exact continuousAt_const.congr hz.symm
    · exact ((h₁.max continuousAt_const).neg).div (hc _ ht).continuousAt h
  have hb : ∀ t ∈ W, deriv f t + A t * f t < 0 := by
    intro t ht
    by_cases h : f t = 0
    · simpa [h] using hd t ht h
    rw [show A t * f t = -max (deriv f t+|f t|) 0 from div_mul_cancel₀ _ h]
    linarith [le_max_left (deriv f t+|f t|) 0,abs_pos.mpr h]
  have hh : ∀ t ∈ Icc 0 (y-x), x+t ∈ W := fun t ht =>
    hW.out hx hy ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hL := sub_nonneg.mpr hxy
  have h₀ : 0 = y-x := by
    refine strictly_falling_zero hL (a := fun t => A (x+t)) (y := fun t => f (x+t))
      (fun t ht => ((ha _ (hh t ht)).comp (by fun_prop : ContinuousAt (fun u => x+u) t)).continuousWithinAt)
      (fun t ht => ((hc _ (hh t ht)).continuousAt.comp (by fun_prop :
        ContinuousAt (fun u => x+u) t)).continuousWithinAt)
      ?_ (left_mem_Icc.mpr hL) (right_mem_Icc.mpr hL) (by simpa) (by simpa)
    intro t ht
    have hm := hh t (Ioo_subset_Icc_self ht)
    refine ⟨_,hb _ hm,?_⟩
    exact (((hc _ hm).differentiableAt one_ne_zero).hasDerivAt.comp t
      ((hasDerivAt_id' t).const_add x)).congr_deriv (by ring)
  linarith

theorem one_of_down (hW : OrdConnected W) (hc : ∀ t ∈ W, ContDiffAt ℝ 1 f t)
    (hd : ∀ t ∈ W, f t = 0 → deriv f t < 0) : AtMost W f 1 := by
  intro S w hmem hw
  have hz : ∀ x ∈ S, f x = 0 := fun x hx => (hw x hx).2.zero (hw x hx).1
  have hs : S.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    rcases le_total x y with h|h
    · exact down_unique hW hc hd (hmem x hx) (hmem y hy) h (hz x hx) (hz y hy)
    · exact (down_unique hW hc hd (hmem y hy) (hmem x hx) h (hz y hy) (hz x hx)).symm
  have h1 : ∀ x ∈ S, w x ≤ 1 := by
    intro x hx
    by_contra! hn
    exact (hd x (hmem x hx) (hz x hx)).ne ((hw x hx).2.one hn)
  exact (Finset.sum_le_sum h1).trans (by simpa)

lemma two_on_span (hW : OrdConnected W) (hc : ∀ t ∈ W, ContDiffAt ℝ 2 f t)
    (hr : ∀ t ∈ W, DifferentiableAt ℝ r t)
    (hd : ∀ t ∈ W, deriv (fun z => r z * deriv f z) t ≠ 0) : AtMost W f 2 := by
  have h₁ : ∀ t ∈ W, ContDiffAt ℝ 1 (deriv f) t :=
    fun _ ht => (hc _ ht).derivWithin (by norm_num)
  have h₂ : AtMost W (fun z => r z * deriv f z) 1 :=
    (no_zeros hd).rolle hW (fun t ht =>
      ((hr _ ht).continuousAt.mul (h₁ _ ht).continuousAt).continuousWithinAt)
  apply AtMost.rolle (n := 1) _ hW (fun t ht => (hc _ ht).continuousAt.continuousWithinAt)
  apply h₂.transfer
  intro t ht m hm hj j hjm
  have hz := hj.zero (by omega)
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl|rfl
  · simp [hz]
  · rw [iteratedDeriv_one]
    change deriv (r * deriv f) t = 0
    rw [((hr _ ht).hasDerivAt.mul
      ((h₁ _ ht).differentiableAt one_ne_zero).hasDerivAt).deriv,hz,hj.one hjm]
    ring

theorem two_of_curvature (hW : OrdConnected W) (hc : ∀ t ∈ W, ContDiffAt ℝ 2 f t)
    (h : ∀ x ∈ W, f x = 0 → ∀ y ∈ W, f y = 0 → x ≤ y →
      ∀ t ∈ Icc x y, DifferentiableAt ℝ r t ∧ deriv (fun z => r z * deriv f z) t ≠ 0) :
    AtMost W f 2 := by
  intro S w hmem hw
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simp
  let x := S.min' hne
  let y := S.max' hne
  have hx := S.min'_mem hne
  have hy := S.max'_mem hne
  have hn := h _ (hmem _ hx) ((hw _ hx).2.zero (hw _ hx).1)
    _ (hmem _ hy) ((hw _ hy).2.zero (hw _ hy).1) (S.min'_le _ hx |>.trans (S.le_max' _ hx))
  have hs : Icc x y ⊆ W := hW.out (hmem _ hx) (hmem _ hy)
  exact two_on_span (r := r) ordConnected_Icc (fun t ht => hc t (hs ht))
    (fun t ht => (hn t ht).1) (fun t ht => (hn t ht).2) S w
    (fun t ht => ⟨S.min'_le _ ht,S.le_max' _ ht⟩) hw



lemma bad_orientation (hW : OrdConnected W) (hc : ∀ t ∈ W, ContDiffAt ℝ 2 f t)
    (h : ¬ AtMost W f 2) : ∃ x ∈ W, f x = 0 ∧ 0 ≤ deriv f x := by
  by_contra! hn
  exact h (fun S w hs hw => (one_of_down hW (fun t ht => (hc _ ht).of_le (by norm_num))
    hn S w hs hw).trans (by norm_num))

lemma bad_span (r : ℝ → ℝ) (hW : OrdConnected W) (hc : ∀ t ∈ W, ContDiffAt ℝ 2 f t)
    (h : ¬ AtMost W f 2) :
    ∃ x ∈ W, f x = 0 ∧ ∃ y ∈ W, f y = 0 ∧ ∃ t ∈ Icc x y,
      ¬ (DifferentiableAt ℝ r t ∧ deriv (fun z => r z * deriv f z) t ≠ 0) := by
  by_contra hn
  exact h (two_of_curvature (r := r) hW hc (fun x hx h₁ y hy h₂ _ t ht =>
    Classical.byContradiction fun hh => hn ⟨x,hx,h₁,y,hy,h₂,t,ht,hh⟩))


end I41.Count
