module

public import I41.Realization
public import I41.Lower.Stability

@[expose] public section

/-! A simultaneous form of all local bounds. This entry point has only
local arguments and Mathlib in its import closure. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41
open Circuit Capture I41.Finite I41.Reduction

lemma Reduction.Shared.bound {b : Block} {w : Windows b} {θ : Params} {B : ℝ → ℝ}
    {F : QuadField} {A : Aff} {c δ : ℝ} (s : Shared w F δ A c θ B) :
    multiplicityCount F δ ≤ 3 := by
  have h := restrict_push (F:=F) (A:=A) (P:=fun Γ => distanceToGraphic Γ < δ)
    (Q:=Located w θ) s.speed fun Γ hp hd => s.hits Γ ⟨hp,hd⟩
  rw [s.change] at h
  exact h.trans (located_bound s.ready fun _ _ h => h)

/-- The actual parameter family saturates both multiplicity bounds on
one physical section. The shooting windows and section inputs are different
coordinates and are related here by the same three geometric orbits. -/
theorem signed_three_on_one_section :
    ∃ (b : Block) (w : Windows b) (G : Transfer), ∃ δ₀ > 0,
      ∀ U ∈ 𝓝 base, ∀ δ ∈ Ioc 0 δ₀, ∀ᶠ h in 𝓝[>] (0:ℝ),
        ∃ k, Lower.Chosen h k ∧ ∀ᶠ ρ in 𝓝[>] (0:ℝ),
          let F := Lower.back ((Lower.tuned h).field ρ)
          F ∈ U ∧ Lower.Signed ((Lower.tuned h).shoot k ρ) ∧
          n F δ = 3 ∧ multiplicityCount F δ = 3 ∧ ∃ t : Fin 3 → ℝ,
            Lower.ThreeShots h k ρ t ∧ Lower.Pattern F (Lower.images h k ρ t) ∧
            ∃ A c θ u, Realization w F δ A c θ (G θ) (Lower.images h k ρ t) u := by
  obtain ⟨b,w,G,ε,hε,H⟩ := exists_shared
  refine ⟨b,w,G,ε,hε,fun U hU δ hδ => ?_⟩
  filter_upwards [Lower.signed_attainment _ (inter_mem hU H) δ hδ.1] with h hh
  obtain ⟨k,hk,hρ⟩ := hh
  refine ⟨k,hk,?_⟩
  filter_upwards [hρ] with ρ he
  obtain ⟨⟨hF,A,c,θ,s⟩,hs,t,ht,hd,hp⟩ := he
  have hS := s.shrink hδ.2
  obtain ⟨hi,hc⟩ := ht.original_cycles
  have hΓ := fun i => And.intro (hc i).1 (And.intro (hc i).2 (hd i))
  have hlo := three_le_count hi hΓ
  have hm := n_le_multiplicityCount (Lower.back ((Lower.tuned h).field ρ)) δ
  have hn := le_antisymm (hm.trans hS.bound) hlo
  exact ⟨hF,hs,hn,le_antisymm hS.bound (hlo.trans hm),t,ht,hp,A,c,θ,_,
    realization_of_three hS hn hi hΓ⟩

/-- Theorem 1.1, the separate p. 3 order bound, and the stability
pattern in shooting-window order. No data or bounds are inputs. -/
theorem local_result :
    (∃ V : Set QuadField, IsOpen V ∧ base ∈ V ∧ ∃ δ₀ > 0, ∀ F ∈ V, ∀ δ ∈ Ioc 0 δ₀,
      n F δ ≤ 3 ∧ multiplicityCount F δ ≤ 3 ∧
      (n F δ = 3 → ∀ Γ ∈ counted F δ, IsHyperbolic F Γ)) ∧
    (∀ U ∈ 𝓝 base, ∀ δ > 0, ∃ F ∈ U, ∃ Γ : Fin 3 → Orbit,
      Injective Γ ∧ IsAttracting F (Γ 0) ∧ IsRepelling F (Γ 1) ∧ IsAttracting F (Γ 2) ∧
      ∀ i, IsPeriodicOrbit F (Γ i) ∧ IsHyperbolic F (Γ i) ∧ distanceToGraphic (Γ i) < δ) ∧
    cyclicity = 3 ∧ multiplicityCyclicity = 3 := by
  refine ⟨?_,?_,theorem_1_1_direct.2.2,multiplicity_cyclicity⟩
  · obtain ⟨V,ho,hv,δ₀,hδ₀,h⟩ := upper_with_multiplicity
    refine ⟨V,ho,hv,δ₀,hδ₀,fun F hF δ hδ => ?_⟩
    have hm := (multiplicity_mono F hδ.2).trans (h F hF)
    exact ⟨(n_le_multiplicityCount F δ).trans hm,hm,three_force_hyperbolic hm⟩
  · intro U hU δ hδ
    obtain ⟨h,k,_,hρ⟩ := (Lower.signed_attainment U hU δ hδ).exists
    obtain ⟨ρ,hF,_,t,ht,hd,h₁,h₂,h₃⟩ := hρ.exists
    obtain ⟨hi,hc⟩ := ht.original_cycles
    exact ⟨_,hF,Lower.images h k ρ t,hi,h₁,h₂,h₃,fun i => ⟨(hc i).1,(hc i).2,hd i⟩⟩

end I41
