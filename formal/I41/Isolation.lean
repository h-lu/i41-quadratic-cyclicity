module

public import I41.Result

@[expose] public section

/-! Isolation by containment and isolation by intersection.

A periodic image meeting a small flow box meets its short section.
The section coordinates of any one periodic image form a closed set,
locally invariant under the first return in both directions. At the
point of least absolute coordinate, the intermediate value theorem
forces a fixed point. This argument uses only the common local flow. -/
noncomputable section
open Set Filter Topology Function

namespace I41

def MeetingIsolated (F : QuadField) (Γ : Orbit) : Prop :=
  IsPeriodicOrbit F Γ ∧ ∃ U : Set Plane, IsOpen U ∧ Γ ⊆ U ∧
    ∀ Δ, IsPeriodicOrbit F Δ → (Δ ∩ U).Nonempty → Δ = Γ

namespace Isolation

variable {F : QuadField} {Γ Δ : Orbit} {p n : Plane} {T ε : ℝ} {P τ : ℝ → ℝ}

lemma segment_iff (hp : IsPeriodicOrbit F Δ) {γ : ℝ → Plane} {I : Set ℝ} {a b : ℝ}
    (hi : IsPreconnected I) (ha : a ∈ I) (hb : b ∈ I)
    (hd : ∀ t ∈ I, HasDerivAt γ (F.eval (γ t)) t) : γ a ∈ Δ ↔ γ b ∈ Δ := by
  have go (x y : ℝ) (hx : x ∈ I) (hy : y ∈ I) (hm : γ x ∈ Δ) : γ y ∈ Δ := by
    obtain ⟨u,_,he,h⟩ := exists_isMinimalPeriodParam hp _ hm
    have hu := fun t => ((h.2.1 (t-x)).comp_sub_const t x).hasDerivWithinAt (s:=I)
    have heq := quadField_ode_unique hi hx
      (fun t ht => (hd t ht).hasDerivWithinAt) (fun t _ => hu t)
      (by simp [he]) y hy
    rw [h.2.2.2.1]
    exact ⟨_,heq.symm⟩
  exact ⟨go a b ha hb,go b a hb ha⟩

lemma return_iff (h : IsFirstReturnMap F Γ p n T P τ ε)
    (hp : IsPeriodicOrbit F Δ) {s : ℝ} (hs : s ∈ Ioo (-ε) ε) :
    p + s • n ∈ Δ ↔ p + P s • n ∈ Δ := by
  obtain ⟨_,_,_,_,_,_,_,_,hP⟩ := h
  obtain ⟨γ,hd,h₀,h₁,hτ,_⟩ := hP s hs
  simpa only [h₀,h₁] using segment_iff hp isPreconnected_Icc
    (left_mem_Icc.mpr hτ.le) (right_mem_Icc.mpr hτ.le) hd

lemma closer {r x : ℝ} (hc : ContinuousOn P (Icc (-r) r))
    (hm : StrictMonoOn P (Icc (-r) r)) (he : P 0 = 0) (hr : 0 < r)
    (hx : x ∈ Icc (-r) r) (hne : P x ≠ x) :
    ∃ y, |y| < |x| ∧ (y = P x ∨ P y = x) := by
  have h₀ : (0:ℝ) ∈ Icc (-r) r := ⟨by linarith,hr.le⟩
  rcases lt_trichotomy x 0 with hn|rfl|hp
  · have hneg : P x < 0 := (hm hx h₀ hn).trans_eq he
    rcases lt_or_gt_of_ne hne with h|h
    · obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc hn.le
        (hc.mono (Icc_subset_Icc hx.1 h₀.2)) (show x ∈ Icc (P x) (P 0) by
          rw [he];exact ⟨h.le,hn.le⟩)
      have hxy : x < y := hy.1.lt_of_ne (fun heq => hne (heq.symm ▸ hy'))
      exact ⟨y,by rw [abs_of_nonpos hy.2,abs_of_neg hn]; exact neg_lt_neg hxy,Or.inr hy'⟩
    · exact ⟨_,by rw [abs_of_neg hneg,abs_of_neg hn];exact neg_lt_neg h,Or.inl rfl⟩
  · exact (hne he).elim
  · have hpos : 0 < P x := he.symm.trans_lt (hm h₀ hx hp)
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨_,by rw [abs_of_pos hpos,abs_of_pos hp];exact h,Or.inl rfl⟩
    · obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc hp.le
        (hc.mono (Icc_subset_Icc h₀.1 hx.2)) (show x ∈ Icc (P 0) (P x) by
          rw [he];exact ⟨hp.le,h.le⟩)
      have hyx : y < x := hy.2.lt_of_ne (fun heq => hne (heq ▸ hy'))
      exact ⟨y,by rw [abs_of_nonneg hy.1,abs_of_pos hp];exact hyx,Or.inr hy'⟩

lemma rigid_section (h : IsFirstReturnMap F Γ p n T P τ ε) (hΓ : IsLimitCycle F Γ) :
    ∃ r > 0, ∀ Δ, IsPeriodicOrbit F Δ → ∀ s : ℝ, |s| < r → p + s • n ∈ Δ → Δ = Γ := by
  obtain ⟨d,hd,hfix⟩ := (isLimitCycle_iff_returnMap_isolated h).mp hΓ
  obtain ⟨hp,_,_,he,hc,_,h₀,_⟩ := id h
  have hpos : 0 < deriv P 0 := (floquetMultiplier_eq_deriv h) ▸ floquetMultiplier_pos hΓ.1
  have hdP := (hc.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).continuousAt
    (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr he,he⟩)
  obtain ⟨a,ha,hpa⟩ := Metric.mem_nhds_iff.mp (hdP (Ioi_mem_nhds hpos))
  let r := min a d / 2
  have hr : 0 < r := half_pos (lt_min ha hd.1)
  have hs : r < min a d := half_lt_self (lt_min ha hd.1)
  have hsub : Icc (-r) r ⊆ Ioo (-d) d := by
    have hrd := hs.trans_le (min_le_right _ _)
    exact Icc_subset_Ioo (neg_lt_neg hrd) hrd
  have he' := hsub.trans (Ioo_subset_Ioo (neg_le_neg hd.2) hd.2)
  have hcont := hc.continuousOn.mono he'
  have hmono : StrictMonoOn P (Icc (-r) r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    intro x hx
    apply hpa
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (abs_le.mpr (interior_subset hx)).trans_lt (hs.trans_le (min_le_left _ _))
  refine ⟨r,hr,fun Δ hΔ s hsr hm => ?_⟩
  let C := Icc (-r) r ∩ (fun t : ℝ => p + t • n) ⁻¹' Δ
  have hC : IsCompact C := isCompact_Icc.inter_right
    ((periodicOrbit_isCompact hΔ).isClosed.preimage (by fun_prop))
  obtain ⟨x,⟨hx,hx'⟩,hmin⟩ := hC.exists_isMinOn ⟨s,abs_le.mp hsr.le,hm⟩
    continuous_abs.continuousOn
  have hx₀ : x = 0 := by
    by_contra hx₀
    obtain ⟨y,hy,hy'⟩ := closer hcont hmono h₀ hr hx (hfix x (hsub hx) hx₀)
    have hyr := abs_le.mp (hy.le.trans (abs_le.mpr hx))
    apply hy.not_ge
    refine hmin ⟨hyr,?_⟩
    rcases hy' with rfl|hy'
    · exact (return_iff h hΔ (he' hx)).mp hx'
    · exact (return_iff h hΔ (he' hyr)).mpr (by rw [hy']; exact hx')
  subst x
  exact Capture.same_orbit hΔ hΓ.1 (by simpa using hx') hp

lemma det_surjective (L : Plane →L[ℝ] Plane)
    (h : det2 (L (1,0)) (L (0,1)) ≠ 0) : Surjective L := by
  have zero (x : Plane) (hx : L x = 0) : x = 0 := by
    have h₁ := det2_clm L x (0,1)
    have h₂ := det2_clm L (1,0) x
    rw [hx] at h₁ h₂
    have ha : det2 x (0,1) = 0 :=
      (mul_eq_zero.mp (h₁.symm.trans (by simp [det2]))).resolve_left h
    have hb : det2 (1,0) x = 0 :=
      (mul_eq_zero.mp (h₂.symm.trans (by simp [det2]))).resolve_left h
    exact Prod.ext (by simpa [det2] using ha) (by simpa [det2] using hb)
  have hi : Injective L.toLinearMap :=
    fun x y hxy => sub_eq_zero.mp (zero (x-y) (by rw [map_sub];exact sub_eq_zero.mpr hxy))
  exact LinearMap.injective_iff_surjective.mp hi

/-- Every point sufficiently close to the given point lies on the
short-time flow of some point of the short transverse segment. -/
lemma box (h : IsFirstReturnMap F Γ p n T P τ ε) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ y in 𝓝 p, ∀ Δ, IsPeriodicOrbit F Δ → y ∈ Δ →
      ∃ s : ℝ, |s| < r ∧ p + s • n ∈ Δ := by
  obtain ⟨_,⟨γ,h₀,hγ⟩,ht,_⟩ := h
  obtain ⟨f⟩ := exists_quadFlow (by norm_num : (-1:ℝ) < 0) (by norm_num : (0:ℝ) < 1)
    h₀ (fun t _ => hγ.2.1 t)
  let param := fun s : ℝ => (F,p + s • n)
  let g := fun v : Plane => f.flow (param v.2) v.1
  have hz : param 0 = (F,p) := by simp [param]
  have hg : g 0 = p := by
    change f.flow (param 0) 0 = p
    rw [hz]; exact f.flow_zero.self_of_nhds
  have hI : (0:ℝ) ∈ Ioo (-1:ℝ) 1 := by constructor <;> norm_num
  have hc : ContDiffAt ℝ (⊤ : ℕ∞) g 0 := by
    let e := fun v : Plane => (v.1,param v.2)
    have hce : ContDiffAt ℝ (⊤ : ℕ∞) e 0 := by unfold e param;fun_prop
    have he : e 0 = (0,F,p) := by simp [e,hz]
    exact (show ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × QuadField × Plane =>
      f.flow q.2 q.1) (e 0) by rw [he];exact f.flow_joint_contDiffAt 0 hI).comp 0 hce
  let L := fderiv ℝ g 0
  have hD : HasFDerivAt g L 0 := (hc.differentiableAt (by simp)).hasFDerivAt
  have h₁ : L (1,0) = F.eval p := by
    have h₁ : HasDerivAt (fun t : ℝ => (t,(0:ℝ))) ((1:ℝ),0) 0 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    have h₂ : HasDerivAt (fun t : ℝ => g (t,0)) (F.eval p) 0 := by
      change HasDerivAt (f.flow (param 0)) (F.eval p) 0
      rw [hz]
      have h₃ := f.flow_hasDerivAt.self_of_nhds 0 hI
      rw [f.flow_zero.self_of_nhds] at h₃
      exact h₃
    exact (hD.comp_hasDerivAt_of_eq 0 h₁ rfl).unique h₂
  have hu : Tendsto param (𝓝 0) (𝓝 (F,p)) := by
    rw [← hz]
    exact (show Continuous param by unfold param;fun_prop).tendsto _
  have h₂ : L (0,1) = n := by
    have h₁ : HasDerivAt (fun s : ℝ => ((0:ℝ),s)) (0,(1:ℝ)) 0 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    have h₂ : HasDerivAt (fun s : ℝ => g (0,s)) n 0 := by
      apply (((hasDerivAt_id' (0:ℝ)).smul_const n).congr_deriv (one_smul _ _)).const_add p
        |>.congr_of_eventuallyEq
      exact hu.eventually f.flow_zero
    exact (hD.comp_hasDerivAt_of_eq 0 h₁ rfl).unique h₂
  have he := (hc.hasStrictFDerivAt hD (by simp)).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr (det_surjective L (by rwa [h₁,h₂])))
  rw [hg] at he
  rw [← he,Filter.eventually_map]
  have hv : Tendsto (fun v : Plane => v.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
  have htime : ∀ᶠ v : Plane in 𝓝 0, v.1 ∈ Ioo (-1:ℝ) 1 :=
    (continuous_fst.tendsto (0:Plane)).eventually (isOpen_Ioo.eventually_mem hI)
  filter_upwards [htime,hv.eventually (isOpen_Ioo.eventually_mem
    (show (0:ℝ) ∈ Ioo (-r) r from ⟨neg_lt_zero.mpr hr,hr⟩)),
    (hu.comp hv).eventually f.flow_zero,(hu.comp hv).eventually f.flow_hasDerivAt]
    with v ht' hs ha hb Δ hΔ hmem
  have hm := (segment_iff hΔ isPreconnected_Ioo ht' hI hb).mp hmem
  rw [ha] at hm
  exact ⟨v.2,abs_lt.mpr hs,hm⟩

end Isolation

/-- For a real planar quadratic field the two neighborhood definitions
of isolation agree, without any hyperbolicity assumption. -/
theorem meeting_iff_limit {F : QuadField} {Γ : Orbit} :
    MeetingIsolated F Γ ↔ IsLimitCycle F Γ := by
  constructor
  · rintro ⟨hp,U,ho,hs,h⟩
    refine ⟨hp,U,ho.mem_nhdsSet.mpr hs,fun Δ hΔ hd => ?_⟩
    obtain ⟨q,hq⟩ := orbit_nonempty hΔ
    exact h Δ hΔ ⟨q,hq,hd hq⟩
  · intro h
    let U := {y : Plane | ∀ Δ, IsPeriodicOrbit F Δ → y ∈ Δ → Δ = Γ}
    refine ⟨h.1,interior U,isOpen_interior,?_,?_⟩
    · intro p hp
      obtain ⟨n,T,P,τ,ε,hP⟩ := exists_isFirstReturnMap_of_periodicOrbit h.1 hp
      obtain ⟨r,hr,hu⟩ := Isolation.rigid_section hP h
      apply mem_interior_iff_mem_nhds.mpr
      apply Filter.mem_of_superset (Isolation.box hP hr)
      intro y hy Δ hΔ hm
      obtain ⟨s,hs,hs'⟩ := hy Δ hΔ hm
      exact hu Δ hΔ s hs hs'
    · rintro Δ hΔ ⟨y,hy,hy'⟩
      exact (show y ∈ U from interior_subset hy') Δ hΔ hy

theorem meeting_count (F : QuadField) (δ : ℝ) :
    {Γ : Orbit | MeetingIsolated F Γ ∧ distanceToGraphic Γ < δ} = counted F δ := by
  ext Γ
  simp only [counted,mem_ofPred_eq,meeting_iff_limit]

/-- The same uniform count and the same simultaneous lower conclusion
when every other periodic image must avoid an open neighborhood. -/
theorem meeting_version :
    (∃ V : Set QuadField, IsOpen V ∧ base ∈ V ∧ ∃ δ₀ > 0, ∀ F ∈ V, ∀ δ ∈ Ioc 0 δ₀,
      {Γ : Orbit | MeetingIsolated F Γ ∧ distanceToGraphic Γ < δ}.encard ≤ 3) ∧
    (∀ U ∈ 𝓝 base, ∀ δ > 0, ∃ F ∈ U, ∃ Γ : Fin 3 → Orbit, Injective Γ ∧
      ∀ i, MeetingIsolated F (Γ i) ∧ IsHyperbolic F (Γ i) ∧ distanceToGraphic (Γ i) < δ) := by
  obtain ⟨V,ho,hv,δ₀,hδ₀,hu⟩ := local_result.1
  refine ⟨⟨V,ho,hv,δ₀,hδ₀,fun F hF δ hδ => ?_⟩,fun U hU δ hδ => ?_⟩
  · rw [meeting_count]
    exact (hu F hF δ hδ).1
  · obtain ⟨F,hF,Γ,hi,h⟩ := sharp U hU δ hδ
    exact ⟨F,hF,Γ,hi,fun i =>
      ⟨meeting_iff_limit.mpr (hyperbolic_is_limit (h i).1 (h i).2.1),(h i).2⟩⟩

end I41
