module

public import I41.Lower.Tracking
public import I41.Common.PeriodicGlue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

/-! Returning from a scalar graph to physical time. The clock is constructed
from its positive continuous speed and is differentiable at both endpoints. -/
noncomputable section
open Set Filter Topology Real Function MeasureTheory
namespace I41.Lower

lemma clock_exists {τ : ℝ → ℝ} (hc : ContinuousOn τ T) (hp : ∀ t ∈ T, 0 < τ t) :
    ∃ φ : ℝ ≃o ℝ, φ 0 = 0 ∧ ∀ t ∈ T, HasDerivAt φ (τ t) t := by
  let g := fun x => τ (clampIcc 0 1 zero_le_one x)
  have hg : Continuous g :=
    (continuousOn_iff_continuous_domRestrict.mp hc).comp (continuous_clampIcc 0 1 zero_le_one)
  have he : EqOn g τ T := fun t ht => congrArg τ (clampIcc_of_mem zero_le_one ht)
  obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMinOn ⟨0,zero_T⟩ hc
  have hm₀ := hp a ha
  have hb : ∀ t, τ a ≤ g t := fun t => hm (clampIcc 0 1 zero_le_one t).2
  let f := fun t => ∫ u in (0:ℝ)..t, g u
  have hf : ∀ t, HasDerivAt f (g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have h0 : f 0 = 0 := intervalIntegral.integral_same
  have hmono : StrictMono f := strictMono_of_deriv_pos fun x =>
    by rw [(hf x).deriv]; exact hm₀.trans_le (hb x)
  have hlin : Monotone (fun t => f t - τ a * t) := by
    have hd (t : ℝ) := (hf t).sub ((hasDerivAt_id' t).const_mul (τ a))
    apply monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
    intro x
    simpa only [(hd x).deriv,mul_one,sub_nonneg] using hb x
  have hsurj : Surjective f := by
    intro t
    let a₁ := min 0 (t/τ a)
    let a₂ := max 0 (t/τ a)
    have hl : f a₁ ≤ t := by
      have h := hlin (min_le_left 0 (t/τ a))
      have h' := (le_div_iff₀ hm₀).mp (min_le_right 0 (t/τ a))
      unfold a₁
      simp only [h0] at h
      linarith
    have hr : t ≤ f a₂ := by
      have h := hlin (le_max_left 0 (t/τ a))
      have h' := (div_le_iff₀ hm₀).mp (le_max_right 0 (t/τ a))
      unfold a₂
      simp only [h0] at h
      linarith
    have hct : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
    exact intermediate_value_univ _ _ hct (show t ∈ Icc _ _ from ⟨hl,hr⟩)
  refine ⟨hmono.orderIsoOfSurjective f hsurj,h0,fun t ht => ?_⟩
  exact (hf t).congr_deriv (he ht)

lemma reverse_unit (t : ℝ) (ht : t ∈ T) : 1-t ∈ T :=
  ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

/-- A single piece of a journey, in physical time, between two marks.
The forbidden section is avoided at all intermediate times. -/
def Ride (F : QuadField) (domain sectionSet : Set Plane) (cost : Plane → ℝ)
    (a b : Plane) (S : Set Plane) (I : ℝ) : Prop :=
  ∃ d > 0, ∃ γ : ℝ → Plane,
    γ 0 = a ∧ γ d = b ∧ γ '' Icc 0 d = S ∧ S ⊆ domain ∧
    (∀ t ∈ Icc 0 d, HasDerivWithinAt γ (F.eval (γ t)) (Icc 0 d) t) ∧
    (∀ t ∈ Ioo 0 d, γ t ∉ sectionSet) ∧
    (∫ t in (0:ℝ)..d, cost (γ t)) = I

variable {F : QuadField} {D Q : Set Plane} {cost : Plane → ℝ} {a b c : Plane}
  {γ : ℝ → Plane} {τ : ℝ → ℝ} {I J : ℝ} {S R : Set Plane}

lemma ride_of_param (hc : ContinuousOn cost D) (hs : ContinuousOn τ T)
    (hp : ∀ t ∈ T, 0 < τ t) (hd : ∀ t ∈ T, γ t ∈ D)
    (hγ : ∀ t ∈ T, HasDerivWithinAt γ (τ t • F.eval (γ t)) T t)
    (hq : ∀ t ∈ Ioo (0:ℝ) 1, γ t ∉ Q) :
    Ride F D Q cost (γ 0) (γ 1) (γ '' T) (∫ t in (0:ℝ)..1, τ t * cost (γ t)) := by
  obtain ⟨φ,h0,hφ⟩ := clock_exists hs hp
  have h₁ : 0 < φ 1 := by rw [← h0]; exact φ.strictMono zero_lt_one
  have h₀ : φ.symm 0 = 0 := by simpa only [h0] using φ.symm_apply_apply 0
  have hm : MapsTo φ.symm (Icc 0 (φ 1)) T := by
    intro t ht
    exact ⟨by simpa only [h₀] using φ.symm.monotone ht.1,
      by simpa using φ.symm.monotone ht.2⟩
  have hi : φ '' T = Icc 0 (φ 1) := by rw [T,φ.image_Icc,h0]
  have hir : φ.symm '' Icc 0 (φ 1) = T := by rw [φ.symm.image_Icc,h₀,φ.symm_apply_apply]
  let v := γ ∘ φ.symm
  have hv : ∀ t ∈ Icc 0 (φ 1), HasDerivWithinAt v (F.eval (v t)) (Icc 0 (φ 1)) t := by
    intro t ht
    have hu := hm ht
    have hn := (hp _ hu).ne'
    have he : (⇑φ ∘ ⇑φ.symm) =ᶠ[𝓝 t] (fun x => x) := Eventually.of_forall φ.apply_symm_apply
    have hx := HasDerivAt.of_comp_left φ.symm.continuous.continuousAt
      (hφ _ hu) (hasDerivAt_id' t) hn he
    have hy := (hγ _ hu).scomp t hx.hasDerivWithinAt hm
    rwa [smul_smul,one_div,inv_mul_cancel₀ hn,one_smul] at hy
  have hvc : ContinuousOn v (Icc 0 (φ 1)) := fun t ht => (hv t ht).continuousWithinAt
  refine ⟨φ 1,h₁,v,by simp [v,h₀],by simp [v],?_,image_subset_iff.mpr hd,hv,?_,?_⟩
  · rw [show v = γ ∘ ⇑φ.symm from rfl,image_comp,hir]
  · intro t ht
    exact hq _ ⟨by simpa only [h₀] using φ.symm.strictMono ht.1,
      by simpa using φ.symm.strictMono ht.2⟩
  · have hT : uIcc (0:ℝ) 1 = T := uIcc_of_le zero_le_one
    have hv' : ContinuousOn (fun t => cost (v t)) (φ '' uIcc 0 1) := by
      rw [hT,hi]
      exact hc.comp hvc (fun _ ht => hd _ (hm ht))
    have hh := intervalIntegral.integral_comp_mul_deriv' (f := φ) (f' := τ)
      (by rw [hT]; exact hφ) (by rw [hT]; exact hs) hv'
    rw [h0] at hh
    rw [← hh]
    exact intervalIntegral.integral_congr fun t _ => by simp [v,mul_comm]

lemma ride_of_negative (hc : ContinuousOn cost D) (hs : ContinuousOn τ T)
    (hp : ∀ t ∈ T, τ t < 0) (hd : ∀ t ∈ T, γ t ∈ D)
    (hγ : ∀ t ∈ T, HasDerivWithinAt γ (τ t • F.eval (γ t)) T t)
    (hq : ∀ t ∈ Ioo (0:ℝ) 1, γ t ∉ Q) :
    Ride F D Q cost (γ 1) (γ 0) (γ '' T) (-(∫ t in (0:ℝ)..1, τ t * cost (γ t))) := by
  let rev := fun t : ℝ => 1-t
  have hm : MapsTo rev T T := fun _ ht => reverse_unit _ ht
  have he : rev '' T = T := by
    refine le_antisymm (image_subset_iff.mpr hm) ?_
    exact fun t ht => ⟨rev t,hm ht,by unfold rev; ring⟩
  let σ := fun t => -τ (rev t)
  have hs' : ContinuousOn σ T := (hs.comp (by unfold rev; fun_prop) hm).neg
  have hp' : ∀ t ∈ T, 0 < σ t := fun _ ht => neg_pos.mpr (hp _ (hm ht))
  have hγ' : ∀ t ∈ T, HasDerivWithinAt (γ ∘ rev) (σ t • F.eval ((γ ∘ rev) t)) T t := by
    intro t ht
    have hu := (hγ _ (hm ht)).scomp t ((hasDerivAt_id' t).const_sub 1).hasDerivWithinAt hm
    simpa only [smul_smul,neg_one_mul] using! hu
  have hq' : ∀ t ∈ Ioo (0:ℝ) 1, (γ ∘ rev) t ∉ Q :=
    fun t ht => hq (1-t) ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have h := ride_of_param (γ := γ ∘ rev) hc hs' hp' (fun t ht => hd _ (hm ht)) hγ' hq'
  have hint : (∫ t in (0:ℝ)..1, σ t * cost ((γ ∘ rev) t)) =
      -(∫ t in (0:ℝ)..1, τ t * cost (γ t)) := by
    simp only [σ,rev,comp_apply,neg_mul,intervalIntegral.integral_neg]
    rw [intervalIntegral.integral_comp_sub_left (fun t => τ t * cost (γ t)) 1,sub_self,sub_zero]
  rw [hint,image_comp,he] at h
  simpa only [comp_apply,rev,sub_zero,sub_self] using h


lemma Ride.join (hu : Ride F D Q cost a b S I) (hv : Ride F D Q cost b c R J)
    (hc : ContinuousOn cost D) (hb : b ∉ Q) :
    Ride F D Q cost a c (S ∪ R) (I+J) := by
  obtain ⟨d,hd,u,hu₀,hu₁,huS,hS,hdu,hqu,hiu⟩ := hu
  obtain ⟨e,he,v,hv₀,hv₁,hvR,hR,hdv,hqv,hiv⟩ := hv
  obtain ⟨w,hw,hw₁,hw₂⟩ := concat_within_two hd he hdu hdv (hu₁.trans hv₀.symm)
  have hw₀ : w 0 = a := (hw₁ 0 ⟨le_rfl,hd.le⟩).trans hu₀
  have hle := le_add_of_nonneg_right (a := d) he.le
  have hw₃ : w (d+e) = c := by rw [hw₂ _ ⟨hle,le_rfl⟩,add_sub_cancel_left,hv₁]
  have hset : w '' Icc 0 (d+e) = S ∪ R := by
    rw [← huS,← hvR]
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      rcases le_total t d with h|h
      · exact Or.inl ⟨t,⟨ht.1,h⟩,(hw₁ t ⟨ht.1,h⟩).symm⟩
      · exact Or.inr ⟨t-d,⟨sub_nonneg.mpr h,by linarith [ht.2]⟩,(hw₂ t ⟨h,ht.2⟩).symm⟩
    · rintro (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
      · exact ⟨t,⟨ht.1,ht.2.trans hle⟩,hw₁ _ ht⟩
      · refine ⟨d+t,⟨add_nonneg hd.le ht.1,by linarith [ht.2]⟩,?_⟩
        rw [hw₂ _ ⟨by linarith [ht.1],by linarith [ht.2]⟩,add_sub_cancel_left]
  have hsub := union_subset hS hR
  refine ⟨d+e,add_pos hd he,w,hw₀,hw₃,hset,hsub,hw,?_,?_⟩
  · intro t ht
    rcases lt_trichotomy t d with h|rfl|h
    · rw [hw₁ _ ⟨ht.1.le,h.le⟩]
      exact hqu _ ⟨ht.1,h⟩
    · rw [hw₁ _ ⟨hd.le,le_rfl⟩,hu₁]
      exact hb
    · rw [hw₂ _ ⟨h.le,ht.2.le⟩]
      exact hqv _ ⟨sub_pos.mpr h,by linarith [ht.2]⟩
  · have hcw : ContinuousOn (fun t => cost (w t)) (Icc 0 (d+e)) :=
      hc.comp (fun t ht => (hw t ht).continuousWithinAt)
        (image_subset_iff.mp (hset.subset.trans hsub))
    have hi₁ := (hcw.mono (Icc_subset_Icc le_rfl hle)).intervalIntegrable_of_Icc
      (μ := volume) hd.le
    have hi₂ := (hcw.mono (Icc_subset_Icc hd.le le_rfl)).intervalIntegrable_of_Icc
      (μ := volume) hle
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,← hiu,← hiv]
    congr 1
    · refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hd.le] at ht
      exact congrArg cost (hw₁ _ ht)
    · calc
        _ = ∫ t in d..d+e, cost (v (t-d)) := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [uIcc_of_le hle] at ht
          exact congrArg cost (hw₂ _ ht)
        _ = _ := by
          rw [intervalIntegral.integral_comp_sub_right (fun t => cost (v t)) d,
            sub_self,add_sub_cancel_left]

lemma Ride.closed (h : Ride F D Q cost a a S I) (ha : a ∈ Q) :
    S ⊆ D ∧ S ∩ Q = {a} ∧
    ∃ γ L, IsMinimalPeriodParam F S γ L ∧ γ 0 = a ∧
      (∫ t in (0:ℝ)..L, cost (γ t)) = I := by
  obtain ⟨d,hd,u,hu₀,hu₁,huS,hS,hdu,hqu,hiu⟩ := h
  have hcl := hu₁.trans hu₀.symm
  obtain ⟨v,hv,hvp,hvS,hv₀⟩ := periodicize_closed_curve hd hdu hcl
  have hvu := quadField_ode_unique isPreconnected_Icc (show (0:ℝ) ∈ Icc 0 d from ⟨le_rfl,hd.le⟩)
    (fun t _ => (hv t).hasDerivWithinAt) hdu hv₀
  have hne : ∀ t ∈ Ioo 0 d, v t ≠ v 0 := by
    intro t ht he
    rw [hvu t (Ioo_subset_Icc_self ht),hv₀,hu₀] at he
    exact hqu t ht (he.symm ▸ ha)
  have hmin : IsMinimalPeriodParam F S v d := by
    refine ⟨hd,hv,hvp,(hvS.trans huS).symm,⟨d/2,hne _ ⟨half_pos hd,half_lt_self hd⟩⟩,?_⟩
    intro t ht hp
    by_contra! hl
    exact hne t ⟨ht,hl⟩ (by simpa using hp 0)
  refine ⟨hS,?_,v,d,hmin,hv₀.trans hu₀,?_⟩
  · ext p
    rw [← huS,mem_singleton_iff]
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,hq⟩
      rcases ht.1.eq_or_lt with h|h
      · rwa [← h]
      rcases ht.2.eq_or_lt with h'|h'
      · rwa [h']
      exact (hqu t ⟨h,h'⟩ hq).elim
    · rintro rfl
      exact ⟨⟨0,⟨le_rfl,hd.le⟩,hu₀⟩,ha⟩
  · rw [← hiu]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hd.le] at ht
    exact congrArg cost (hvu t ht)


end I41.Lower
