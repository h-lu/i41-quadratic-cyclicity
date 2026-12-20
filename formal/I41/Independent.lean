module

public import I41.Reduction.Upper
public import I41.Sharp

@[expose] public section

/-! The complete local argument by passage, multiplicity and attainment.
The imports here do not include any single-nest or global cycle estimates. -/

noncomputable section
open Set Filter Topology
namespace I41

theorem upper_with_multiplicity : UpperWithMultiplicity := by
  obtain ⟨δ,hδ,h⟩ := Reduction.actual_upper
  obtain ⟨V,hsub,ho,hv⟩ := mem_nhds_iff.mp h
  exact ⟨V,ho,hv,δ,hδ,fun _ hF => hsub hF⟩

theorem n_le_multiplicityCount (F : QuadField) (δ : ℝ) : n F δ ≤ multiplicityCount F δ := by
  classical
  refine ENat.forall_natCast_le_iff_le.mp fun k hk => ?_
  obtain ⟨t,ht,he⟩ := exists_subset_encard_eq (s:=counted F δ) hk
  have hf := finite_of_encard_le_coe he.le
  have hs : ∀ Γ ∈ hf.toFinset, IsLimitCycle F Γ ∧ distanceToGraphic Γ < δ :=
    fun Γ hΓ => ht (hf.mem_toFinset.mp hΓ)
  refine le_iSup_of_le hf.toFinset (le_iSup_of_le hs ?_)
  calc
    (k : ℕ∞) = ∑ _Γ ∈ hf.toFinset, (1 : ℕ∞) := by
      simp [← he]
      rw [← Set.encard_coe_eq_coe_finsetCard,hf.coe_toFinset]
    _ ≤ _ := Finset.sum_le_sum (fun Γ hΓ => one_le_limitCycleMultiplicity (hs Γ hΓ).1.1)

theorem multiplicity_mono (F : QuadField) {δ η : ℝ} (h : δ ≤ η) :
    multiplicityCount F δ ≤ multiplicityCount F η :=
  iSup_le fun S => iSup_le fun hs => le_iSup_of_le S (le_iSup_of_le
    (show ∀ Γ ∈ S, IsLimitCycle F Γ ∧ distanceToGraphic Γ < η from
      fun Γ hΓ => ⟨(hs Γ hΓ).1,(hs Γ hΓ).2.trans_le h⟩) le_rfl)

theorem upper_direct : Upper := by
  obtain ⟨V,ho,hv,δ,hδ,h⟩ := upper_with_multiplicity
  exact ⟨V,ho,hv,δ,hδ,fun F hF => (n_le_multiplicityCount F δ).trans (h F hF)⟩

theorem theorem_1_1_direct : Theorem11 :=
  ⟨upper_direct,sharp,cyclicity_eq_three upper_direct sharp⟩

def multiplicityCyclicity : ℕ∞ :=
  ⨅ (V : Set QuadField) (_ : IsOpen V) (_ : base ∈ V) (δ : ℝ) (_ : 0 < δ),
    ⨆ (F : QuadField) (_ : F ∈ V), multiplicityCount F δ

theorem multiplicity_cyclicity : multiplicityCyclicity = 3 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨V,ho,hv,δ,hδ,h⟩ := upper_with_multiplicity
    exact iInf_le_of_le V (iInf_le_of_le ho (iInf_le_of_le hv
      (iInf_le_of_le δ (iInf_le_of_le hδ (iSup_le fun F => iSup_le (h F))))))
  · refine le_iInf fun V => le_iInf fun ho => le_iInf fun hv =>
      le_iInf fun δ => le_iInf fun hδ => ?_
    obtain ⟨F,hF,Γ,hi,h⟩ := sharp V (ho.mem_nhds hv) δ hδ
    exact le_iSup_of_le F (le_iSup_of_le hF ((three_le_count hi h).trans (n_le_multiplicityCount F δ)))

/-- The two counts agree and are exactly three for the same actual field
in every prescribed neighborhood and at every sufficiently small radius. -/
theorem exact_nearby_with_multiplicity :
    ∃ δ₀ > 0, ∀ U ∈ 𝓝 base, ∀ δ ∈ Ioc 0 δ₀, ∃ F ∈ U, n F δ = 3 ∧
      multiplicityCount F δ = 3 ∧ ∃ Γ : Fin 3 → Orbit, Function.Injective Γ ∧ ∀ i,
        IsPeriodicOrbit F (Γ i) ∧ IsHyperbolic F (Γ i) ∧ distanceToGraphic (Γ i) < δ := by
  obtain ⟨V,ho,hv,δ₀,hδ₀,h⟩ := upper_with_multiplicity
  refine ⟨δ₀,hδ₀,fun U hU δ hδ => ?_⟩
  obtain ⟨F,hF,Γ,hi,hΓ⟩ := sharp (U ∩ V) (inter_mem hU (ho.mem_nhds hv)) δ hδ.1
  have h₁ := three_le_count hi hΓ
  have h₂ := n_le_multiplicityCount F δ
  have h₃ := (multiplicity_mono F hδ.2).trans (h F hF.2)
  exact ⟨F,hF.1,le_antisymm (h₂.trans h₃) h₁,le_antisymm h₃ (h₁.trans h₂),Γ,hi,hΓ⟩

/-- The consequence on p. 3 holds for any field where the multiplicity
sum is at most three, including every field in our common neighborhood. -/
theorem three_force_hyperbolic {F : QuadField} {δ : ℝ}
    (hm : multiplicityCount F δ ≤ 3) (hn : n F δ = 3) :
    ∀ Γ ∈ counted F δ, IsHyperbolic F Γ := by
  classical
  intro Γ hΓ
  have hf := finite_of_encard_le_coe (s:=counted F δ) (k:=3) (by simpa [n] using hn.le)
  have hc : (hf.toFinset.card : ℕ∞) = 3 := by
    rw [← Set.encard_coe_eq_coe_finsetCard,hf.coe_toFinset];exact hn
  have hs : ∀ Δ ∈ hf.toFinset, IsLimitCycle F Δ ∧ distanceToGraphic Δ < δ :=
    fun _ hΔ => hf.mem_toFinset.mp hΔ
  have hu : ∑ Δ ∈ hf.toFinset, limitCycleMultiplicity F Δ ≤ 3 :=
    (show ∑ Δ ∈ hf.toFinset, limitCycleMultiplicity F Δ ≤ multiplicityCount F δ from
      le_iSup_of_le hf.toFinset (le_iSup_of_le hs le_rfl)).trans hm
  apply (isHyperbolic_iff_limitCycleMultiplicity_eq_one hΓ.1.1).mpr
  refine le_antisymm ?_ (one_le_limitCycleMultiplicity hΓ.1.1)
  by_contra! h
  have hp : ∑ Δ ∈ hf.toFinset, ((1 : ℕ∞) + if Δ = Γ then 1 else 0) ≤ 3 := by
    refine le_trans (Finset.sum_le_sum ?_) hu
    intro Δ hΔ
    by_cases he : Δ = Γ
    · subst Δ
      rw [ite_eq_left rfl]
      exact (ENat.add_one_le_iff (by simp)).mpr h
    · rw [ite_eq_right he,add_zero]
      exact one_le_limitCycleMultiplicity (hs _ hΔ).1.1
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_ite_eq',hf.mem_toFinset,hΓ,
    ite_true,nsmul_eq_mul,mul_one,hc] at hp
  norm_num at hp

theorem uniform_three_force_hyperbolic :
    ∃ V : Set QuadField, IsOpen V ∧ base ∈ V ∧ ∃ δ₀ > 0,
      ∀ F ∈ V, ∀ δ ∈ Ioc 0 δ₀, n F δ = 3 → ∀ Γ ∈ counted F δ, IsHyperbolic F Γ := by
  obtain ⟨V,ho,hv,δ₀,hδ₀,h⟩ := upper_with_multiplicity
  exact ⟨V,ho,hv,δ₀,hδ₀,fun F hF _ hδ => three_force_hyperbolic
    ((multiplicity_mono F hδ.2).trans (h F hF))⟩

end I41
