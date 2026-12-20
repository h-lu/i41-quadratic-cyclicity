module

public import I41.Independent
public import I41.Reduction.Zeros
public import I41.Count.Saturation

@[expose] public section

/-! A single field realizing the two sharp bounds on its actual first
return interval. The set of displacement zeros is exactly the set of
three inputs coming from the three geometric images. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41
open Circuit Capture I41.Finite I41.Reduction I41.Count

variable {F : QuadField} {A : Aff} {c δ ε : ℝ} {θ : Params}
  {b : Block} {w : Windows b} {B : ℝ → ℝ} {Γ : Fin 3 → Orbit}

structure Realization (w : Windows b) (F : QuadField) (δ : ℝ) (A : Aff) (c : ℝ)
    (θ : Params) (B : ℝ → ℝ) (Γ : Fin 3 → Orbit) (u : Fin 3 → ℝ) : Prop where
  shared : Shared w F δ A c θ B
  actual : Return w θ B
  distinct : Injective Γ
  cycles : ∀ i, IsPeriodicOrbit F (Γ i) ∧ IsHyperbolic F (Γ i) ∧ distanceToGraphic (Γ i) < δ
  all_cycles : periodicNear F δ = range Γ
  different : Injective u
  hits : ∀ i, OnSection w F A θ B (Γ i) (u i)
  all_zeros : roots (W w θ) (I41.Count.delta b θ B) = range u
  tight : Interlacing b w θ B

lemma Reduction.Shared.shrink (s : Shared w F ε A c θ B) (h : δ ≤ ε) :
    Shared w F δ A c θ B :=
  ⟨s.speed,s.change,s.ready,fun _ hΓ => s.hits _ ⟨hΓ.1,hΓ.2.trans_le h⟩⟩

lemma realization_of_three (s : Shared w F δ A c θ B) (hn : n F δ = 3)
    (hi : Injective Γ)
    (hc : ∀ i, IsPeriodicOrbit F (Γ i) ∧ IsHyperbolic F (Γ i) ∧ distanceToGraphic (Γ i) < δ) :
    Realization w F δ A c θ B Γ (input w A ∘ Γ) := by
  have hg (i) : Γ i ∈ periodicNear F δ := ⟨(hc i).1,(hc i).2.2⟩
  have r := s.actual ⟨_,hg 0⟩
  have hp (i) := s.on_section (hg i)
  have hu : Injective (input w A ∘ Γ) :=
    fun i j he => hi (s.injective (hg i) (hg j) he)
  have hz := r.count.exhaust hu fun i => ⟨(hp i).domain,(hp i).zero⟩
  refine ⟨s,r,hi,hc,?_,hu,hp,hz,interlacing r ?_⟩
  · refine ((finite_range Γ).eq_of_subset_of_encard_le (range_subset_iff.mpr hg) ?_).symm
    rw [← s.counted_eq,hi.encard_range]
    simpa [n] using hn.le
  · rw [hz,hu.encard_range]
    simp

theorem sharp_on_one_section :
    ∃ (b : Block) (w : Windows b) (G : Transfer), ∃ δ₀ > 0,
      ∀ U ∈ 𝓝 base, ∀ δ ∈ Ioc 0 δ₀, ∃ F ∈ U, n F δ = 3 ∧ multiplicityCount F δ = 3 ∧
        ∃ A c θ Γ u, Realization w F δ A c θ (G θ) Γ u := by
  obtain ⟨b,w,G,ε,hε,H⟩ := exists_shared
  obtain ⟨η,hη,Hη⟩ := exact_nearby_with_multiplicity
  refine ⟨b,w,G,min ε η,lt_min hε hη,fun U hU δ hδ => ?_⟩
  obtain ⟨hδ₁,hδ₂⟩ := le_min_iff.mp hδ.2
  obtain ⟨F,⟨hF,hS⟩,hn,hm,Γ,hi,hc⟩ :=
    Hη _ (inter_mem hU H) δ ⟨hδ.1,hδ₂⟩
  obtain ⟨A,c,θ,s⟩ := hS
  exact ⟨F,hF,hn,hm,A,c,θ,Γ,_,realization_of_three (s.shrink hδ₁) hn hi hc⟩

end I41
