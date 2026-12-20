module

public import I41.Compatible
public import I41.ReturnOrders

@[expose] public section

/-! The literal two-inclusion convention, with strict inequalities,
and the simultaneous statements for an arbitrary compatible metric. -/
noncomputable section
open Set Filter Topology Metric Function
namespace I41

variable {Y : Type*} [MetricSpace Y] {δ : ℝ}

lemma hausdorff_lt_iff_compact {S T : Set Y} (hs : IsCompact S) (ht : IsCompact T)
    (hS : S.Nonempty) (hT : T.Nonempty) :
    hausdorffDist S T < δ ↔
      (∀ x ∈ S, ∃ y ∈ T, dist x y < δ) ∧ (∀ y ∈ T, ∃ x ∈ S, dist x y < δ) := by
  constructor
  · intro h
    have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded hS hT hs.isBounded ht.isBounded
    exact ⟨fun _ hx => exists_dist_lt_of_hausdorffDist_lt hx h hf,
      fun _ hy => exists_dist_lt_of_hausdorffDist_lt' hy h hf⟩
  · rintro ⟨h,k⟩
    obtain ⟨x,hx,hmax⟩ := hs.exists_isMaxOn hS (continuous_infDist_pt T).continuousOn
    obtain ⟨y,hy,kmax⟩ := ht.exists_isMaxOn hT (continuous_infDist_pt S).continuousOn
    have h₁ : infDist x T < δ := (infDist_lt_iff hT).mpr (h _ hx)
    have h₂ : infDist y S < δ := (infDist_lt_iff hS).mpr (by
      obtain ⟨z,hz,hd⟩ := k _ hy
      exact ⟨z,hz,(dist_comm _ _).trans_lt hd⟩)
    refine lt_of_le_of_lt (hausdorffDist_le_of_infDist ?_ ?_ ?_) (max_lt h₁ h₂)
    · exact infDist_nonneg.trans (le_max_left _ _)
    · intro z hz
      exact (hmax hz).trans (le_max_left _ _)
    · intro z hz
      exact (kmax hz).trans (le_max_right _ _)

theorem hausdorff_iff {F : QuadField} {Γ : Orbit} (hp : IsPeriodicOrbit F Γ) :
    distanceToGraphic Γ < δ ↔
      (∀ z ∈ Γ, ∃ p ∈ graphic, dist (poincareEmbed z) p < δ) ∧
      (∀ p ∈ graphic, ∃ z ∈ Γ, dist (poincareEmbed z) p < δ) := by
  rw [distanceToGraphic,hausdorff_lt_iff_compact
    ((periodicOrbit_isCompact hp).image continuous_poincareEmbed) graphic_compact
    ((orbit_nonempty hp).image _) graphic_nonempty]
  simp only [forall_mem_image,exists_mem_image]

namespace Compatible

variable (e : PoincareDisc ≃ₜ Y) {F : QuadField} {Γ : Orbit}

def both (Γ : Orbit) (δ : ℝ) : Prop :=
  (∀ z ∈ Γ, ∃ p ∈ graphic, dist (e (poincareEmbed z)) (e p) < δ) ∧
  (∀ p ∈ graphic, ∃ z ∈ Γ, dist (e (poincareEmbed z)) (e p) < δ)

theorem distance_iff (hp : IsPeriodicOrbit F Γ) : distance e Γ < δ ↔ both e Γ δ := by
  have hs := ((periodicOrbit_isCompact hp).image continuous_poincareEmbed).image e.continuous
  have ht := graphic_compact.image e.continuous
  rw [distance,hausdorff_lt_iff_compact hs ht
    (((orbit_nonempty hp).image _).image _) (graphic_nonempty.image _)]
  simp only [both,forall_mem_image,exists_mem_image]

open Circuit I41.Finite I41.Reduction I41.Count

def images (F : QuadField) (δ : ℝ) := {Γ : Orbit | IsPeriodicOrbit F Γ ∧ both e Γ δ}

def totalCyclicity : ℕ∞ :=
  ⨅ (V : Set QuadField) (_ : IsOpen V) (_ : base ∈ V) (r : ℝ) (_ : 0 < r),
    ⨆ (F : QuadField) (_ : F ∈ V), total e F r

lemma total_mono {ε : ℝ} (h : δ ≤ ε) : total e F δ ≤ total e F ε :=
  iSup_le fun S => iSup_le fun hs => le_iSup_of_le S (le_iSup_of_le
    (show ∀ Γ ∈ S, IsLimitCycle F Γ ∧ distance e Γ < ε from
      fun Γ hΓ => ⟨(hs Γ hΓ).1,(hs Γ hΓ).2.trans_le h⟩) le_rfl)

lemma number_mono {ε : ℝ} (h : δ ≤ ε) : number e F δ ≤ number e F ε :=
  encard_mono fun _ hΓ => ⟨hΓ.1,hΓ.2.trans_le h⟩

lemma lower (hδ : 0 < δ) (U : Set QuadField) (hU : U ∈ 𝓝 base) :
    ∃ F ∈ U, 3 ≤ number e F δ ∧ 3 ≤ total e F δ ∧ ∃ Γ : Fin 3 → Orbit,
      Injective Γ ∧ IsAttracting F (Γ 0) ∧ IsRepelling F (Γ 1) ∧ IsAttracting F (Γ 2) ∧
      ∀ i, Γ i ∈ images e F δ ∧ IsHyperbolic F (Γ i) := by
  obtain ⟨r,hr,t⟩ := to_metric e hδ
  obtain ⟨F,hF,Γ,hi,h₁,h₂,h₃,h⟩ := local_result.2.1 U hU r hr
  have hs : range Γ ⊆ {g : Orbit | IsLimitCycle F g ∧ distance e g < δ} := by
    rintro _ ⟨i,rfl⟩
    exact ⟨hyperbolic_is_limit (h i).1 (h i).2.1,t F _ (h i).1 (h i).2.2⟩
  refine ⟨F,hF,?_,?_,Γ,hi,h₁,h₂,h₃,fun i => ⟨⟨(h i).1,
    (distance_iff e (h i).1).mp (t _ _ (h i).1 (h i).2.2)⟩,(h i).2.1⟩⟩
  · have hn := encard_mono hs
    rw [hi.encard_range] at hn
    simpa [number] using hn
  · have hf := finite_range Γ
    have hp : ∀ g ∈ hf.toFinset, IsLimitCycle F g ∧ distance e g < δ :=
      fun _ hg => hs (hf.mem_toFinset.mp hg)
    refine le_iSup_of_le hf.toFinset (le_iSup_of_le hp ?_)
    have hu : (∑ _g ∈ hf.toFinset, (1:ℕ∞)) = 3 := by
      simp [← Set.encard_coe_eq_coe_finsetCard,hi.encard_range]
    rw [← hu]
    exact Finset.sum_le_sum (fun _ hg => one_le_limitCycleMultiplicity (hp _ hg).1.1)

theorem total_cyclicity : totalCyclicity e = 3 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨V,ho,hv,ε,hε,hu⟩ := upper e
    exact iInf_le_of_le V (iInf_le_of_le ho (iInf_le_of_le hv
      (iInf_le_of_le ε (iInf_le_of_le hε (iSup_le fun F => iSup_le fun hf => (hu F hf).2)))))
  · refine le_iInf fun V => le_iInf fun ho => le_iInf fun hv =>
      le_iInf fun δ => le_iInf fun hδ => ?_
    obtain ⟨F,hF,_,hh,_⟩ := lower e hδ V (ho.mem_nhds hv)
    exact le_iSup_of_le F (le_iSup_of_le hF hh)

theorem metric_result :
    (∃ V : Set QuadField, IsOpen V ∧ base ∈ V ∧ ∃ r > 0, ∀ F ∈ V, ∀ ε ∈ Ioc 0 r,
      number e F ε ≤ 3 ∧ total e F ε ≤ 3) ∧
    (∃ r > 0, ∀ U ∈ 𝓝 base, ∀ ε ∈ Ioc 0 r, ∃ F ∈ U,
      number e F ε = 3 ∧ total e F ε = 3 ∧ ∃ Γ : Fin 3 → Orbit, Injective Γ ∧
      IsAttracting F (Γ 0) ∧ IsRepelling F (Γ 1) ∧ IsAttracting F (Γ 2) ∧
      ∀ i, IsPeriodicOrbit F (Γ i) ∧ IsHyperbolic F (Γ i) ∧ both e (Γ i) ε) ∧
    localCyclicity e = 3 ∧ totalCyclicity e = 3 := by
  obtain ⟨V,ho,hv,r,hr,hu⟩ := upper e
  have h (F) (hF : F ∈ V) (ε) (hε : ε ∈ Ioc 0 r) :=
    And.intro ((number_mono e hε.2).trans (hu _ hF).1) ((total_mono e hε.2).trans (hu _ hF).2)
  refine ⟨⟨V,ho,hv,r,hr,h⟩,⟨r,hr,fun U hU ε hε => ?_⟩,cyclicity e,total_cyclicity e⟩
  obtain ⟨F,⟨hF,hV⟩,hn,ht,Γ,hi,h₁,h₂,h₃,hΓ⟩ :=
    lower e hε.1 _ (inter_mem hU (ho.mem_nhds hv))
  have hb := h F hV ε hε
  exact ⟨F,hF,le_antisymm hb.1 hn,le_antisymm hb.2 ht,Γ,hi,h₁,h₂,h₃,fun i =>
      ⟨(hΓ i).1.1,(hΓ i).2,(hΓ i).1.2⟩⟩

variable {b : Block} {w : Windows b} {θ : Params} {B : ℝ → ℝ} {A : Aff} {r c : ℝ}

structure SectionCount (w : Windows b) (F : QuadField) (δ : ℝ) (A : Aff) (θ : Params)
    (B : ℝ → ℝ) : Prop where
  finite : (images e F δ).Finite
  number_eq : number e F δ = (finite.toFinset.card : ℕ∞)
  total_eq : total e F δ = ∑ Γ ∈ finite.toFinset, zeroOrder (I41.Count.delta b θ B) (input w A Γ)
  distinct : InjOn (input w A) (images e F δ)
  actual : ∀ Γ ∈ images e F δ, IsLimitCycle F Γ ∧ OnSection w F A θ B Γ (input w A Γ)
  geometric : number e F δ ≤ 3
  weighted : total e F δ ≤ 3
  passage : (images e F δ).Nonempty → Return w θ B

theorem restricted_sum (s : Shared w F r A c θ B)
    (hs : images e F δ ⊆ periodicNear F r) : SectionCount e w F δ A θ B := by
  have hf := s.finite.subset hs
  have he : {Γ | IsLimitCycle F Γ ∧ distance e Γ < δ} = images e F δ := by
    ext Γ
    exact ⟨fun h => ⟨h.1.1,(distance_iff e h.1.1).mp h.2⟩,
      fun h => ⟨s.isolated (hs h),(distance_iff e h.1).mpr h.2⟩⟩
  have eq : ∑ Γ ∈ hf.toFinset, limitCycleMultiplicity F Γ =
      ∑ Γ ∈ hf.toFinset, zeroOrder (I41.Count.delta b θ B) (input w A Γ) :=
    Finset.sum_congr rfl (fun _ hx => (s.on_section (hs (hf.mem_toFinset.mp hx))).order_eq)
  have ht : total e F δ = ∑ Γ ∈ hf.toFinset, limitCycleMultiplicity F Γ := by
    apply le_antisymm
    · refine iSup_le fun S => iSup_le fun hS => Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro Γ hΓ
        apply hf.mem_toFinset.mpr
        rw [← he]
        exact hS Γ hΓ
      · intros;exact bot_le
    · refine le_iSup_of_le _ (le_iSup_of_le ?_ le_rfl)
      intro Γ hΓ
      change Γ ∈ {Γ | IsLimitCycle F Γ ∧ distance e Γ < δ}
      rw [he]
      exact hf.mem_toFinset.mp hΓ
  refine ⟨hf,by rw [number,he,hf.encard_eq_coe_toFinset_card],ht.trans eq,
    s.injective.mono hs,fun _ h => ⟨s.isolated (hs h),s.on_section (hs h)⟩,?_,?_,
    fun hn => s.actual (hn.mono hs)⟩
  · rw [number,he]
    apply le_trans (encard_mono hs)
    rw [← s.counted_eq]
    exact (n_le_multiplicityCount F r).trans s.bound
  · rw [ht]
    apply le_trans _ s.bound
    refine le_iSup_of_le _ (le_iSup_of_le ?_ le_rfl)
    intro Γ hΓ
    have h := hs (hf.mem_toFinset.mp hΓ)
    exact ⟨s.isolated h,h.2⟩

/-- The section is chosen once per field and works for every smaller
radius. The metric is chosen before taking the uniform radius. -/
theorem common_section :
    ∃ (b : Block) (w : Windows b) (G : Transfer), ∃ r > 0,
      ∃ V : Set QuadField, IsOpen V ∧ base ∈ V ∧ ∀ F ∈ V, ∃ (A : Aff) (c : ℝ) (θ : Params),
        0 < c ∧ F.pushforward A c = field θ ∧
        ∀ δ ∈ Ioc 0 r, SectionCount e w F δ A θ (G θ) := by
  obtain ⟨b,w,G,ε,hε,H⟩ := exists_shared
  obtain ⟨r,hr,t⟩ := from_metric e hε
  obtain ⟨V,hV,ho,hv⟩ := _root_.mem_nhds_iff.mp H
  refine ⟨b,w,G,r,hr,V,ho,hv,fun F hF => ?_⟩
  obtain ⟨A,c,θ,s⟩ := hV hF
  refine ⟨A,c,θ,s.speed,s.change,fun δ hδ => restricted_sum e s ?_⟩
  intro Γ hΓ
  exact ⟨hΓ.1,t F _ hΓ.1 (((distance_iff e hΓ.1).mpr hΓ.2).trans_le hδ.2)⟩

end Compatible

end I41
