module

public import I41.Independent

@[expose] public section

/-! Change of the fixed metric on the closed hemisphere. We allow every
metric inducing its topology, by representing the same compact space in
a metric space via a homeomorphism. Both inclusions are transported. -/
noncomputable section
open Set Filter Topology Metric
namespace I41.Compatible

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

lemma uniform_images [CompactSpace X] {f : X → Y} (hf : Continuous f)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ S T : Set X, S.Nonempty → T.Nonempty → hausdorffDist S T < ε →
      hausdorffDist (f '' S) (f '' T) < δ := by
  obtain ⟨ε,hε,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) (δ/2) (half_pos hδ)
  refine ⟨ε,hε,fun S T hS hT hs => ?_⟩
  have ht := hausdorffEDist_ne_top_of_nonempty_of_bounded hS hT
    (isCompact_univ.isBounded.subset (subset_univ S))
    (isCompact_univ.isBounded.subset (subset_univ T))
  refine lt_of_le_of_lt (hausdorffDist_le_of_mem_dist (half_pos hδ).le ?_ ?_) (half_lt_self hδ)
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hd⟩ := exists_dist_lt_of_hausdorffDist_lt hx hs ht
    exact ⟨f y,mem_image_of_mem _ hy,(h hd).le⟩
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,hd⟩ := exists_dist_lt_of_hausdorffDist_lt' hy hs ht
    rw [dist_comm] at hd
    exact ⟨f x,mem_image_of_mem _ hx,(h hd).le⟩

variable (e : PoincareDisc ≃ₜ Y) {δ : ℝ}

def distance (Γ : Orbit) : ℝ :=
  hausdorffDist (e '' (poincareEmbed '' Γ)) (e '' graphic)

lemma to_metric (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (F : QuadField) (Γ : Orbit), IsPeriodicOrbit F Γ →
      distanceToGraphic Γ < ε → distance e Γ < δ := by
  obtain ⟨ε,hε,h⟩ := uniform_images e.continuous hδ
  exact ⟨ε,hε,fun _ _ hp => h _ _ ((orbit_nonempty hp).image _) graphic_nonempty⟩

lemma from_metric (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (F : QuadField) (Γ : Orbit), IsPeriodicOrbit F Γ →
      distance e Γ < ε → distanceToGraphic Γ < δ := by
  let _ := e.compactSpace
  obtain ⟨ε,hε,h⟩ := uniform_images e.symm.continuous hδ
  refine ⟨ε,hε,fun F Γ hp hs => ?_⟩
  have hh := h _ _ (((orbit_nonempty hp).image _).image _) (graphic_nonempty.image _) hs
  have hi : Function.LeftInverse e.symm e := e.symm_apply_apply
  rw [hi.image_image,hi.image_image] at hh
  exact hh

def number (F : QuadField) (δ : ℝ) : ℕ∞ :=
  {Γ : Orbit | IsLimitCycle F Γ ∧ distance e Γ < δ}.encard

def total (F : QuadField) (δ : ℝ) : ℕ∞ :=
  cycleMultiplicityIn F (fun Γ => distance e Γ < δ)

def localCyclicity : ℕ∞ :=
  ⨅ (V : Set QuadField) (_ : IsOpen V) (_ : base ∈ V) (r : ℝ) (_ : 0 < r),
    ⨆ (F : QuadField) (_ : F ∈ V), number e F r

theorem upper :
    ∃ V : Set QuadField, IsOpen V ∧ base ∈ V ∧ ∃ ε > 0, ∀ F ∈ V,
      number e F ε ≤ 3 ∧ total e F ε ≤ 3 := by
  obtain ⟨V,ho,hv,r,hr,hu⟩ := upper_with_multiplicity
  obtain ⟨ε,hε,h⟩ := from_metric e hr
  refine ⟨V,ho,hv,ε,hε,fun F hf => ⟨?_,?_⟩⟩
  · refine le_trans (encard_mono ?_) ((n_le_multiplicityCount F r).trans (hu F hf))
    exact fun Γ hΓ => ⟨hΓ.1,h F Γ hΓ.1.1 hΓ.2⟩
  · refine le_trans ?_ (hu F hf)
    exact iSup_le fun S => iSup_le fun hs => le_iSup_of_le S (le_iSup_of_le
      (show ∀ Γ ∈ S, IsLimitCycle F Γ ∧ distanceToGraphic Γ < r from
        fun Γ hΓ => ⟨(hs Γ hΓ).1,h F Γ (hs Γ hΓ).1.1 (hs Γ hΓ).2⟩) le_rfl)

theorem sharp (U : Set QuadField) (hU : U ∈ 𝓝 base) (hδ : 0 < δ) :
    ∃ F ∈ U, ∃ Γ : Fin 3 → Orbit, Function.Injective Γ ∧
      ∀ i, IsPeriodicOrbit F (Γ i) ∧ IsHyperbolic F (Γ i) ∧ distance e (Γ i) < δ := by
  obtain ⟨ε,hε,h⟩ := to_metric e hδ
  obtain ⟨F,hF,Γ,hi,hΓ⟩ := I41.sharp U hU ε hε
  exact ⟨F,hF,Γ,hi,fun i => ⟨(hΓ i).1,(hΓ i).2.1,h F _ (hΓ i).1 (hΓ i).2.2⟩⟩

theorem cyclicity : localCyclicity e = 3 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨V,ho,hv,ε,hε,hu⟩ := upper e
    exact iInf_le_of_le V (iInf_le_of_le ho (iInf_le_of_le hv
      (iInf_le_of_le ε (iInf_le_of_le hε (iSup_le fun F => iSup_le fun hf => (hu F hf).1)))))
  · refine le_iInf fun V => le_iInf fun ho => le_iInf fun hv =>
      le_iInf fun δ => le_iInf fun hδ => ?_
    obtain ⟨F,hF,Γ,hi,hΓ⟩ := sharp e V (ho.mem_nhds hv) hδ
    refine le_iSup_of_le F (le_iSup_of_le hF ?_)
    have hs : range Γ ⊆ {g : Orbit | IsLimitCycle F g ∧ distance e g < δ} := by
      rintro _ ⟨i,rfl⟩
      exact ⟨hyperbolic_is_limit (hΓ i).1 (hΓ i).2.1,(hΓ i).2.2⟩
    have hn := encard_mono hs
    rw [hi.encard_range] at hn
    simpa [number] using hn

end I41.Compatible
