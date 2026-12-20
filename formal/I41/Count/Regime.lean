module

public import I41.Count.Narrow

@[expose] public section

/-! Uniform orientation when a is at most a fixed multiple of d².
The multiple is arbitrary and is chosen before the parameter ball
and the closing slope. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
open Circuit
set_option maxRecDepth 4096

variable {b : Block} {w : Windows b} {θ : Params} {C β ρ h x N L : ℝ} {B : ℝ → ℝ}

lemma pad_small : Tendsto pad (𝓝 Circuit.center) (𝓝 0) := by
  obtain ⟨ha,hd,hl⟩ := small_coeff
  unfold pad
  simpa only [abs_zero,mul_zero,add_zero] using
    (((ha.abs.const_mul 2).add (hd.const_mul 2)).add hl.abs)

lemma Root.small_narrow (p : Root w θ B C β ρ h) (hL : 1 ≤ L) (hN : N = 100*L)
    (hd : 0 < d θ) (h₁ : N^2*d θ ≤ 1/100) (h₂ : |lin θ| *N ≤ 1/100)
    (ha : a θ ≤ L*d θ^2) (hz : centralHeight b θ h ≤ L*d θ^2)
    (hr : N*d θ ≤ b.δ/2) : (half b θ h 1).Narrow (N*d θ) := by
  have hN' : 1 ≤ N := by linarith only [hL,hN]
  have hr' : 0 < N*d θ := mul_pos (by linarith) hd
  have v := p.pin (Or.inl rfl)
  have he : (half b θ h 1).z 0 = centralHeight b θ h := runAt_initial _ _ _ _ _
  have he' : (half b θ h 1).s.a = a θ := rfl
  have hp := v.Dpos v.zero
  rw [v.D_zero,he,he'] at hp
  have ha' : |a θ| ≤ L*d θ^2 := abs_le.mpr ⟨by linarith only [hp,hz],ha⟩
  refine ⟨v.toValid,hr',⟨hr'.le,hr.trans (side_length p.reg (Or.inl rfl)).1.le⟩,rfl,hd,
    show d θ ≤ N*d θ by nlinarith only [hd,hN'],?_,?_,?_,?_⟩
  · change (N*d θ)^2 ≤ d θ/100
    linarith only [mul_le_mul_of_nonneg_right h₁ hd.le]
  · rw [he,mul_pow]
    exact hz.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hL,hN,hN']) (sq_nonneg _))
  · change |a θ| ≤ d θ*(N*d θ)/100
    rw [hN]; linarith only [ha']
  · change |lin θ| *(N*d θ) ≤ d θ/100
    linarith only [mul_le_mul_of_nonneg_right h₂ hd.le]

lemma short_scale (b : Block) (hN : 0 < N) (hρ : 0 < ρ) (C : ℝ) :
    ∃ x > 0, x ≤ b.δ/2 ∧ 8*x+2*cost ρ C*x < 1/N*(1/300) := by
  have hc : 0 < 8+2*cost ρ C := by linarith only [cost_large hρ C]
  let y := (1/N*(1/300))/(8+2*cost ρ C)
  have hy : 0 < y := by unfold y; positivity
  refine ⟨min (b.δ/2) (y/2),lt_min (half_pos b.δpos) (half_pos hy),min_le_left _ _,?_⟩
  have h : min (b.δ/2) (y/2) < y := (min_le_right _ _).trans_lt (half_lt_self hy)
  have hs := (lt_div_iff₀ hc).mp h
  linarith only [hs]

lemma small_data (L N : ℝ) (hx : 0 < x) :
    ∀ᶠ θ in 𝓝 Circuit.center, N*d θ ≤ x ∧ N^2*d θ ≤ 1/100 ∧ |lin θ| *N ≤ 1/100 ∧
      8*(L*d θ^2+pad θ) ≤ x*x^3 := by
  obtain ⟨_,hd,hl⟩ := small_coeff
  have h₁ := (hd.const_mul N).eventually_lt_const (show N*0 < x by simpa)
  have h₂ := (hd.const_mul (N^2)).eventually_lt_const (show N^2*0 < 1/100 by norm_num)
  have h₃ := (hl.abs.mul_const N).eventually_lt_const (show |(0:ℝ)| *N < 1/100 by norm_num)
  have h₄ := ((((hd.pow 2).const_mul L).add pad_small).const_mul 8).eventually_lt_const
    (show 8*(L*(0:ℝ)^2+0) < x*x^3 by simpa using mul_pos hx (pow_pos hx 3))
  filter_upwards [h₁,h₂,h₃,h₄] with θ ha hb hc hd
  exact ⟨ha.le,hb.le,hc.le,hd.le⟩

lemma narrow_near (w : Windows b) (hL : 1 ≤ L) (hρ : 0 < ρ) (C : ℝ) :
    ∃ β₀ > 0, ∀ᶠ θ in 𝓝 Circuit.center, 0 < d θ → a θ ≤ L*d θ^2 →
      ∀ β ≤ β₀, ∀ B h, Root w θ B C β ρ h → centralHeight b θ h ≤ L*d θ^2 →
        deriv (logSlope b θ B) h < 0 := by
  let N := 100*L
  have hN : 0 < N := by unfold N;linarith
  obtain ⟨x,hx,hy,he⟩ := short_scale b hN hρ C
  refine ⟨ρ*(x*x^3)/8,by positivity,?_⟩
  filter_upwards [away_near hx hy,small_data L N hx] with θ s H
  obtain ⟨hr,h₁,h₂,h₃⟩ := H
  intro hd ha β hb B h p hz
  have q := p.small_narrow hL rfl hd h₁ h₂ ha hz (hr.trans hy)
  have h₄ : 8*β/ρ ≤ x*x^3 := by rw [div_le_iff₀ hρ]; linarith only [hb]
  have h₅ : 8*(centralHeight b θ h+pad θ) ≤ x*x^3 := by linarith only [hz,h₃]
  apply p.narrow_sign hd s q hr (p.outer_low hd.le s h₅ h₄)
  rw [show d θ/(N*d θ) = 1/N by field_simp]
  exact he

lemma bounded_orientation (w : Windows b) (hL : 10000 ≤ L) (hρ : 0 < ρ) (C : ℝ) :
    ∃ β₀ > 0, ∀ᶠ θ in 𝓝 Circuit.center, d θ ≤ 0 ∨ a θ ≤ L*d θ^2 →
      ∀ β ≤ β₀, ∀ B h, Root w θ B C β ρ h → deriv (logSlope b θ B) h < 0 := by
  obtain ⟨β₁,hβ₁,h₁⟩ := narrow_near w (show 1 ≤ L by linarith) hρ C
  let β₂ := slopeBound ρ (Root.threshold ρ C/(1/1000))
  refine ⟨min (slopeBound ρ 0) (min β₁ β₂),
    lt_min (slopeBound_pos _ _) (lt_min hβ₁ (slopeBound_pos _ _)),?_⟩
  filter_upwards [h₁,small_coeff.2.1.eventually_lt_const (half_pos b.δpos)] with θ H hd'
  intro ha β hβ B h p
  obtain ⟨hb₀,hb⟩ := le_min_iff.mp hβ
  obtain ⟨hb₁,hb₂⟩ := le_min_iff.mp hb
  have hd := p.pole hb₀
  have hu := ha.resolve_left hd.not_ge
  rcases le_total (centralHeight b θ h) (L*d θ^2) with hz|hz
  · exact H hd hu β hb₁ B h p hz
  · let m := √(centralHeight b θ h)
    have hm : 0 < m := sqrt_pos_of_pos p.central
    have hz₀ : centralHeight b θ h = m^2 := (sq_sqrt p.central.le).symm
    have hs : d θ ≤ m/100 := by
      have h' := (mul_le_mul_of_nonneg_right hL (sq_nonneg (d θ))).trans (hz.trans hz₀.le)
      by_contra! h
      nlinarith only [h',pow_lt_pow_left₀ h (show 0 ≤ m/100 by positivity) (by decide : 2 ≠ 0)]
    exact p.wide_sign hd.le hd'.le hm hz₀ hs (hu.trans (hz.trans hz₀.le)) hb₂

lemma Closing.simple_count (p : Closing w.minus.big C β B) (g : Good b θ)
    (hc : AtMost (W w θ) (logSlope b θ B) 1) : AtMost (W w θ) (delta b θ B) 2 := by
  apply AtMost.rolle (n := 1) _ (W_interval w g)
    (fun _ hx => (p.delta_smooth g hx).continuousAt.continuousWithinAt)
  apply hc.transfer
  intro x hx m hm hj
  have he : deriv (delta b θ B) =ᶠ[𝓝 x] fun y => 1-exp (logSlope b θ B y) :=
    (eventually_mem_set.mpr ((W_open w g).mem_nhds hx)).mono fun _ hy =>
      (p.delta_deriv g hy).deriv
  exact jets_log (p.log_smooth g hx) he (by omega) hj

theorem bounded_pole_count (hb : Small b) (hw : Admissible w) (C L : ℝ) :
    ∃ β₀ > 0, ∀ᶠ θ in 𝓝 Circuit.center, d θ ≤ 0 ∨ a θ ≤ L*d θ^2 →
      ∀ β ≤ β₀, ∀ B, Closing w.minus.big C β B →
        AtMost (W w θ) (logSlope b θ B) 1 ∧ AtMost (W w θ) (delta b θ B) 2 := by
  obtain ⟨ε,he,hs⟩ := hw
  have hp := half_pos he
  obtain ⟨β₀,hβ,h₁⟩ := bounded_orientation w (le_max_left 10000 L) hp C
  refine ⟨β₀,hβ,?_⟩
  filter_upwards [hb.regular,hs,h₁] with θ g hsec H
  intro ha β h B p
  have ha' : d θ ≤ 0 ∨ a θ ≤ max 10000 L*d θ^2 :=
    ha.imp_right (fun ha => ha.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
  have H' : AtMost (W w θ) (logSlope b θ B) 1 := by
    apply one_of_down (W_interval w g.toGood) (fun _ hx =>
      (p.log_smooth g.toGood hx).of_le (by norm_num))
    intro t ht hz
    exact H ha' β h B t ⟨g,ht,p,hp,by rw [mul_div_cancel₀ ε (by norm_num : (2:ℝ) ≠ 0)];exact hsec,hz⟩
  exact ⟨H',p.simple_count g.toGood H'⟩

end I41.Count
