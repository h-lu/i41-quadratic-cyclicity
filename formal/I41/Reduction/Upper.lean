module

public import I41.Reduction.Transport

@[expose] public section

/-! Transfer of the return-map bound to the full twelve-dimensional
coefficient space. Each change of section preserves the multiplicity of
each orbit and distinct geometric images stay distinct. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41.Reduction
open Circuit Capture

lemma restrict_push {F : QuadField} {A : Aff} {a : ℝ} {P Q : Orbit → Prop}
    (ha : 0 < a) (h : ∀ Γ, IsPeriodicOrbit F Γ → P Γ → Q (A '' Γ)) :
    cycleMultiplicityIn F P ≤ cycleMultiplicityIn (F.pushforward A a) Q := by
  rw [cycleMultiplicityIn_pushforward (A:=A) (P:=fun Γ => Q (A '' Γ))
    (Q:=Q) ha F (fun _ => Iff.rfl)]
  exact iSup_le fun S => iSup_le fun hs => le_iSup_of_le S (le_iSup_of_le
    (show ∀ Γ ∈ S, IsLimitCycle F Γ ∧ Q (A '' Γ) from
      fun Γ hΓ => ⟨(hs Γ hΓ).1,h _ (hs Γ hΓ).1.1 (hs Γ hΓ).2⟩) le_rfl)

theorem canonical_near :
    ∃ η > 0, ∀ᶠ F in 𝓝 origin, cycleMultiplicityIn F (Near η) ≤ 3 := by
  obtain ⟨ε,he,H⟩ := canonical_count
  obtain ⟨f,hf,hcd,hEq,_⟩ := local_slice
  have hf' : Tendsto f (𝓝 origin) (𝓝 0) := by simpa only [hf] using hcd.continuousAt.tendsto
  have hp : Tendsto parameters (𝓝 0) (𝓝 Circuit.center) := by
    simpa only [parameters_zero] using parameters_cont.tendsto 0
  refine ⟨ε/2,half_pos he,?_⟩
  filter_upwards [hEq,hf'.eventually nonsingular,hf'.eventually (moving_transport he),
    (hp.comp hf').eventually H] with F hF hn hu hc
  have hs := restrict_push (F:=F) (A:=affineMap (f F)) (P:=Near (ε/2))
    (Q:=Near ε) (inv_pos.mpr hn.2) (fun Γ _ => hu Γ)
  rw [transformed hn.1 hn.2 hF] at hs
  exact hs.trans hc

theorem actual_upper : ∃ δ > 0, ∀ᶠ F in 𝓝 base, multiplicityCount F δ ≤ 3 := by
  obtain ⟨η,hη,h⟩ := canonical_near
  obtain ⟨δ,hδ,ht⟩ := fixed_transport hη
  have hc := canonicalize_cont.tendsto base
  rw [canonicalize_base] at hc
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hc.eventually h] with F hF
  exact (restrict_push (A:=fixed) (F:=F) (P:=fun Γ => distanceToGraphic Γ < δ)
    (Q:=Near η) (inv_pos.mpr (mul_pos two_pos lam_pos)) (ht F)).trans hF

end I41.Reduction
