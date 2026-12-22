module

public import I41.Result

@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace I41
theorem Palomar.theorem_1_1 :
    (∃ V : Set QuadField, IsOpen V ∧ base ∈ V ∧ ∃ δ₀ > 0, ∀ F ∈ V, ∀ δ ∈ Ioc 0 δ₀,
      n F δ ≤ 3 ∧ multiplicityCount F δ ≤ 3 ∧
      (n F δ = 3 → ∀ Γ ∈ counted F δ, IsHyperbolic F Γ)) ∧
    (∀ U ∈ 𝓝 base, ∀ δ > 0, ∃ F ∈ U, ∃ Γ : Fin 3 → Orbit,
      Injective Γ ∧ IsAttracting F (Γ 0) ∧ IsRepelling F (Γ 1) ∧ IsAttracting F (Γ 2) ∧
      ∀ i, IsPeriodicOrbit F (Γ i) ∧ IsHyperbolic F (Γ i) ∧ distanceToGraphic (Γ i) < δ) ∧
    cyclicity = 3 ∧ multiplicityCyclicity = 3 := I41.local_result
end I41
