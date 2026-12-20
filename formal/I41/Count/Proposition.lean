module

public import I41.Count.Phase

@[expose] public section

/-! Uniform multiplicity on the whole through interval, public v4
Proposition 3.1. No bound on passage time or minimum height is used. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
open Circuit
set_option maxRecDepth 4096

variable {b : Block} {θ : Params} {w : Windows b} {y C β ρ : ℝ}

lemma deep_width (b : Block) (C : ℝ) (hp : 0 < ρ) :
    ∃ y > 0, y ≤ b.δ/2 ∧ cost ρ C*y ≤ 1/10^32*b.δ^2 := by
  have h := b.δpos
  have hc : 0 < cost ρ C := by linarith only [cost_large hp C]
  refine ⟨min (b.δ/2) ((1/10^32*b.δ^2)/cost ρ C),by positivity,min_le_left _ _,?_⟩
  rw [mul_comm,← le_div_iff₀ hc]
  exact min_le_right _ _

lemma deep_near (hp : 0 < ρ) (hy : 0 < y) (hδ : y ≤ b.δ/2)
    (hc : cost ρ C*y ≤ 1/10^32*b.δ^2) :
    ∃ β₀ > 0, ∀ᶠ θ in 𝓝 Circuit.center, 0 < d θ → (1/y)^2*d θ^2 < a θ →
      ∀ β ≤ β₀, Deep b θ (√(a θ)) y C β ρ := by
  have hr := reachFactor_pos
  refine ⟨min (slopeBound ρ (1/(seed/200))) (ρ*y^3/16),
    lt_min (slopeBound_pos _ _) (by positivity),?_⟩
  have hs := small_coeff.1.eventually_lt_const (show 0 < (y/reachFactor)^2 by positivity)
  filter_upwards [away_near hy hδ,hs] with θ h h₁
  intro hd ha β hb
  have ha₀ := lt_trans (show 0 < (1/y)^2*d θ^2 by positivity) ha
  have hm := sqrt_pos_of_pos ha₀
  have he := sq_sqrt ha₀.le
  obtain ⟨h₂,h₃⟩ := le_min_iff.mp hb
  refine ⟨hp,h,hm,?_,he.symm,hd.le,?_,h₂,h₃,hc⟩
  · rw [mul_comm,← le_div_iff₀ hr]
    by_contra! hn
    linarith only [h₁,he,pow_lt_pow_left₀ hn (div_pos hy hr).le (by decide : 2 ≠ 0)]
  · rw [mul_comm,← div_le_iff₀ hy]
    have H : (d θ/y)^2 < a θ := by
      rw [show d θ/y = 1/y*d θ by ring,mul_pow]
      exact ha
    by_contra! hn
    linarith only [he,H,pow_lt_pow_left₀ hn hm.le (by decide : 2 ≠ 0)]

theorem full_count (hb : Small b) (hw : Admissible w) (C : ℝ) :
    ∃ β₀ > 0, ∀ᶠ θ in 𝓝 Circuit.center, ∀ β ≤ β₀, ∀ B : ℝ → ℝ,
      Closing w.minus.big C β B →
      AtMost (W w θ) (logSlope b θ B) 2 ∧ AtMost (W w θ) (delta b θ B) 3 := by
  obtain ⟨ε,he,hsec⟩ := hw
  have hp := half_pos he
  obtain ⟨y,hy,hδ,hc⟩ := deep_width b C hp
  obtain ⟨β₁,hβ₁,h₁⟩ := bounded_pole_count hb ⟨ε,he,hsec⟩ C ((1/y)^2)
  obtain ⟨β₂,hβ₂,h₂⟩ := deep_near hp hy hδ hc
  refine ⟨min β₁ β₂,lt_min hβ₁ hβ₂,?_⟩
  filter_upwards [hb.regular,hsec,h₁,h₂] with θ g hs H K
  intro β hβ B p
  obtain ⟨hb₁,hb₂⟩ := le_min_iff.mp hβ
  have bound : AtMost (W w θ) (logSlope b θ B) 2 := by
    by_cases h : d θ ≤ 0 ∨ a θ ≤ (1/y)^2*d θ^2
    · exact fun S ω hS hω => ((H h β hb₁ B p).1 S ω hS hω).trans (by decide)
    push Not at h
    apply (K h.1 h.2 β hb₂).count g _ p
    rw [mul_div_cancel₀ ε (by norm_num : (2:ℝ) ≠ 0)]
    exact hs
  exact ⟨bound,p.displacement_count g.toGood bound⟩

/-- v4, Proposition 3.1 on any fixed sufficiently small block and any
nested face windows with the required strict section margins. -/
theorem proposition_3_1 (hb : Small b) (hw : Admissible w) : Proposition31 w := by
  intro C
  obtain ⟨β,hβ,h⟩ := full_count hb hw C
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨r,hr,β,hβ,?_⟩
  intro θ ht B p
  exact hh (by rwa [dist_eq_norm]) β le_rfl B p

/-- The displayed chart conditions are simultaneously satisfied, uniformly
for all blocks small enough, using the explicit nested windows. -/
theorem reference_count : ∃ r > 0, ∀ b : Block, b.δ ≤ r →
    Proposition31 (referenceWindows b) := by
  obtain ⟨r,hr,h⟩ := small_blocks
  exact ⟨r,hr,fun b hb => proposition_3_1 (h b hb) (reference_admissible b)⟩

theorem exists_count : ∃ b : Block, Proposition31 (referenceWindows b) := by
  obtain ⟨b,hb⟩ := exists_small
  exact ⟨b,proposition_3_1 hb (reference_admissible b)⟩

end I41.Count
