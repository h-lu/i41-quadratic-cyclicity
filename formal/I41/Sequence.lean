module

public import I41.Periods

@[expose] public section

/-! One sequence, a fixed counting radius, and three simultaneous
hyperbolic orbits with unbounded prime periods. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41
open Circuit I41.Finite I41.Reduction

def tolerance (j : ℕ) : ℝ := 1/(j+1:ℝ)

lemma tolerance_pos (j : ℕ) : 0 < tolerance j := by unfold tolerance; positivity
lemma tolerance_zero : Tendsto tolerance atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

structure Triple {b : Block} (w : Windows b) (G : Transfer) (r : ℝ) (j : ℕ)
    (F : QuadField) (Γ : Fin 3 → Orbit) : Prop where
  perturbation : F ≠ base
  coefficients : dist F base < tolerance j
  distinct : Injective Γ
  cycles : ∀ i, IsPeriodicOrbit F (Γ i) ∧ IsHyperbolic F (Γ i) ∧
    distanceToGraphic (Γ i) < tolerance j
  stability : Lower.Pattern F Γ
  parameters : ∃ h ∈ Ioo 0 (tolerance j), ∃ k, Lower.Chosen h k ∧
    ∃ ρ ∈ Ioo 0 (tolerance j), ∃ t, Lower.ThreeShots h k ρ t ∧
      F = Lower.back ((Lower.tuned h).field ρ) ∧ Γ = Lower.images h k ρ t ∧
      Lower.Signed ((Lower.tuned h).shoot k ρ)
  exact_counts : n F r = 3 ∧ multiplicityCount F r = 3
  common : ∃ A c θ u, Realization w F r A c θ (G θ) Γ u

lemma triples : ∃ (b : Block) (w : Windows b) (G : Transfer), ∃ r > 0,
    ∀ j : ℕ, ∃ F Γ, Triple w G r j F Γ := by
  obtain ⟨b,w,G,r,hr,H⟩ := exists_shared
  obtain ⟨ε,hε,hb⟩ := no_base_periodic
  refine ⟨b,w,G,r,hr,fun j => ?_⟩
  have hj := tolerance_pos j
  have hu := inter_mem (Metric.ball_mem_nhds base hj) H
  have hn : Ioo 0 (tolerance j) ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT hj
  have ht := lt_min hj (lt_min hr hε)
  obtain ⟨h,hh,k,hk,hρ⟩ :=
    ((eventually_mem_set.mpr hn).and (Lower.signed_attainment _ hu _ ht)).exists
  obtain ⟨ρ,hρ,⟨hF,A,c,θ,s⟩,hs,t,hT,hd,hp⟩ := ((eventually_mem_set.mpr hn).and hρ).exists
  let F := Lower.back ((Lower.tuned h).field ρ)
  let Γ := Lower.images h k ρ t
  obtain ⟨hi,hc⟩ := hT.original_cycles
  have hv (i) : Γ i ∈ periodicNear F r :=
    ⟨(hc i).1,(hd i).trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hne : F ≠ base := by
    have hv₀ : Γ 0 ∈ periodicNear F ε :=
      ⟨(hc 0).1,(hd 0).trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
    intro he
    rw [he,hb] at hv₀
    exact hv₀
  have hp' (i) := And.intro (hc i).1 (And.intro (hc i).2 (hv i).2)
  have lo := three_le_count hi hp'
  have mid := n_le_multiplicityCount F r
  have he := le_antisymm (mid.trans s.bound) lo
  exact ⟨F,Γ,hne,hF,hi,fun i => ⟨(hc i).1,(hc i).2,(hd i).trans_le (min_le_left _ _)⟩,
    hp,⟨h,hh,k,hk,ρ,hρ,t,hT,rfl,rfl,hs⟩,⟨he,le_antisymm s.bound (lo.trans mid)⟩,
    A,c,θ,_,realization_of_three s he hi hp'⟩

theorem simultaneous_sequence :
    ∃ (b : Block) (w : Windows b) (G : Transfer), ∃ r > 0,
      ∃ (F : ℕ → QuadField) (Γ : ℕ → Fin 3 → Orbit)
        (γ : ℕ → Fin 3 → ℝ → Plane) (T : ℕ → Fin 3 → ℝ),
        Tendsto F atTop (𝓝 base) ∧
        (∀ j, Triple w G r j (F j) (Γ j)) ∧
        (∀ j i, IsMinimalPeriodParam (F j) (Γ j i) (γ j i) (T j i)) ∧
        (∀ i, Tendsto (fun j => distanceToGraphic (Γ j i)) atTop (𝓝 0) ∧
              Tendsto (fun j => T j i) atTop atTop) := by
  obtain ⟨b,w,G,r,hr,H⟩ := triples
  choose F Γ ht using H
  have hperiod (j : ℕ) (i : Fin 3) : ∃ γ T, IsMinimalPeriodParam (F j) (Γ j i) γ T := by
    have hp := ((ht j).cycles i).1
    obtain ⟨p,hp₀⟩ := orbit_nonempty hp
    obtain ⟨γ,T,_,hγ⟩ := exists_isMinimalPeriodParam hp p hp₀
    exact ⟨γ,T,hγ⟩
  choose γ T hT using hperiod
  have hf : Tendsto F atTop (𝓝 base) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [tolerance_zero.eventually (gt_mem_nhds hε)] with j hj
    exact (ht j).coefficients.trans hj
  refine ⟨b,w,G,r,hr,F,Γ,γ,T,hf,ht,hT,fun i => ?_⟩
  have hd : Tendsto (fun j => distanceToGraphic (Γ j i)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Metric.hausdorffDist_nonneg)
      (fun j => ((ht j).cycles i).2.2.le) tolerance_zero
  exact ⟨hd,prime_period_tendsto (γ:=fun j => γ j i) hf hd (Eventually.of_forall fun j => hT j i)⟩

end I41
