module

public import I41.Reduction.Flights

@[expose] public section

/-! One physical return section and one input interval for all near
periodic orbits of an arbitrary twelve-coefficient perturbation.
The section and the change of coordinates are chosen before the orbits. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41.Reduction
open Circuit Capture I41.Finite

def periodicNear (F : QuadField) (δ : ℝ) : Set Orbit :=
  {Γ | IsPeriodicOrbit F Γ ∧ distanceToGraphic Γ < δ}

variable {F : QuadField} {A : Aff} {c δ : ℝ} {θ : Params}
  {b : Block} {w : Windows b} {B : ℝ → ℝ} {Γ : Orbit}

lemma reduce_near {P : Params → Prop} {η : ℝ} (hη : 0 < η)
    (h : ∀ᶠ θ in 𝓝 Circuit.center, P θ) :
    ∃ δ > 0, ∀ᶠ F in 𝓝 base, ∃ (A : Aff) (c : ℝ) (θ : Params), 0 < c ∧
      F.pushforward A c = field θ ∧ P θ ∧ ∀ Γ ∈ periodicNear F δ, Near η (A '' Γ) := by
  obtain ⟨δ,hδ,hd⟩ := fixed_transport (half_pos hη)
  obtain ⟨f,hf,hcd,hEq,_⟩ := local_slice
  have hc := canonicalize_cont.tendsto base
  rw [canonicalize_base] at hc
  have hf' : Tendsto f (𝓝 origin) (𝓝 0) := by simpa only [hf] using hcd.continuousAt.tendsto
  have hp : Tendsto parameters (𝓝 0) (𝓝 Circuit.center) := by
    simpa only [parameters_zero] using parameters_cont.tendsto 0
  have hk := hf'.comp hc
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hc.eventually hEq,hk.eventually nonsingular,hk.eventually (moving_transport hη),
    (hp.comp hk).eventually h] with F he hn hu hh
  let k := f (canonicalize F)
  refine ⟨fixed.trans (affineMap k),(scale k)⁻¹ * (2*lam)⁻¹,parameters k,
    mul_pos (inv_pos.mpr hn.2) (inv_pos.mpr (mul_pos two_pos lam_pos)),?_,hh,?_⟩
  · rw [← QuadField.pushforward_comp]
    exact transformed hn.1 hn.2 he
  · intro Γ hΓ
    have H := hu _ (hd F Γ hΓ.1 hΓ.2)
    rw [image_image] at H
    exact H

structure Shared (w : Windows b) (F : QuadField) (δ : ℝ) (A : Aff) (c : ℝ)
    (θ : Params) (B : ℝ → ℝ) : Prop where
  speed : 0 < c
  change : F.pushforward A c = field θ
  ready : Ready w θ B
  hits : ∀ Γ ∈ periodicNear F δ, Located w θ (A '' Γ)

theorem exists_shared :
    ∃ (b : Block) (w : Windows b) (G : Transfer), ∃ δ > 0, ∀ᶠ F in 𝓝 base,
      ∃ A c θ, Shared w F δ A c θ (G θ) := by
  obtain ⟨b,w,G,hr⟩ := exists_ready
  obtain ⟨η,hη,h⟩ := near_located w
  obtain ⟨δ,hδ,H⟩ := reduce_near hη (hr.and h)
  refine ⟨b,w,G,δ,hδ,?_⟩
  filter_upwards [H] with F hF
  obtain ⟨A,c,θ,hc,he,⟨hg,hl⟩,hu⟩ := hF
  refine ⟨A,c,θ,hc,he,hg,fun Γ hΓ => hl _ ?_ (hu Γ hΓ)⟩
  rw [← he]
  exact (QuadField.isPeriodicOrbit_pushforward hc).mpr hΓ.1

def input (w : Windows b) (A : Aff) (Γ : Orbit) := sample w (A '' Γ)
def onRay (b : Block) (A : Aff) (h : ℝ) := A.symm (affine b.δ h)
def sectionRay (b : Block) (A : Aff) := A.symm '' ray b

lemma Shared.injective (s : Shared w F δ A c θ B) :
    InjOn (input w A) (periodicNear F δ) := by
  intro Γ hΓ Δ hΔ he
  exact (image_injective.mpr A.injective) ((s.hits Γ hΓ).sample_inj (s.hits Δ hΔ) he)

lemma Shared.actual (s : Shared w F δ A c θ B) (hn : (periodicNear F δ).Nonempty) :
    Return w θ B := by
  obtain ⟨Γ,hΓ⟩ := hn
  exact (s.hits Γ hΓ).actual s.ready

/-- The physical time of flight is positive and no point of the whole
chosen open ray is hit at an intermediate time. -/
lemma Shared.traverse (s : Shared w F δ A c θ B) (hn : (periodicNear F δ).Nonempty)
    {h : ℝ} (hh : h ∈ W w θ) :
    onRay b A h ∈ sectionRay b A ∧ onRay b A (back b θ B h) ∈ sectionRay b A ∧
    Traverse F (sectionRay b A) (onRay b A h) (onRay b A (back b θ B h)) := by
  have r := s.actual hn
  exact ⟨mem_image_of_mem _ (r.starts hh),mem_image_of_mem _ (r.ends hh),
    pull_traverse s.speed s.change (r.traverse hh)⟩

lemma Shared.unique_hit (s : Shared w F δ A c θ B) (hΓ : Γ ∈ periodicNear F δ) :
    Γ ∩ sectionRay b A = {onRay b A (input w A Γ)} := by
  have p := s.hits Γ hΓ
  have hp := (p.prime s.ready p.sample_hit).1
  have hi : LeftInverse A.symm A := A.symm_apply_apply
  have e := congrArg (Set.image A.symm) hp
  rw [Set.image_inter A.symm.injective,hi.image_image,image_singleton] at e
  exact e

lemma Shared.first (s : Shared w F δ A c θ B) (hΓ : Γ ∈ periodicNear F δ) :
    let h := input w A Γ
    ∃ T P τ ε, IsFirstReturnMap F Γ (onRay b A h) (A.symm.linear (b.δ,1)) T P τ ε ∧
      (fun t => coord h (Capture.shift (back b θ B) h t)) =ᶠ[𝓝 0] fun t => P (coord h t) := by
  have p := s.hits Γ hΓ
  obtain ⟨T,P,τ,ε,hp,he⟩ := p.first s.ready p.sample_hit
  exact ⟨_,P,_,ε,pull_first s.speed s.change hp,he⟩

lemma Shared.order (s : Shared w F δ A c θ B) (hΓ : Γ ∈ periodicNear F δ) :
    limitCycleMultiplicity F Γ = returnMultiplicity (Capture.shift (back b θ B) (input w A Γ)) := by
  have p := s.hits Γ hΓ
  have he := QuadField.limitCycleMultiplicity_pushforward (A:=A) s.speed F Γ
  rw [s.change] at he
  exact he.symm.trans (p.multiplicity s.ready p.sample_hit)

lemma Shared.isolated (s : Shared w F δ A c θ B) (hΓ : Γ ∈ periodicNear F δ) :
    IsLimitCycle F Γ := by
  obtain ⟨_,_,_,_,hp,_⟩ := s.first hΓ
  apply isLimitCycle_of_returnMultiplicity_lt_top hp
  rw [← limitCycleMultiplicity_eq_returnMultiplicity hp,s.order hΓ]
  have p := s.hits Γ hΓ
  have hw := weight_eq (p.actual s.ready) (p.in_W s.ready)
  exact hw.ge.trans_lt (ENat.natCast_lt_top _)

lemma Shared.counted_eq (s : Shared w F δ A c θ B) :
    counted F δ = periodicNear F δ :=
  Set.Subset.antisymm (fun _ h => ⟨h.1.1,h.2⟩) fun _ h => ⟨s.isolated h,h.2⟩

/-- What a single original orbit contributes to the common return. -/
structure OnSection (w : Windows b) (F : QuadField) (A : Aff) (θ : Params)
    (B : ℝ → ℝ) (Γ : Orbit) (h : ℝ) : Prop where
  domain : h ∈ W w θ
  unique : Γ ∩ sectionRay b A = {onRay b A h}
  zero : I41.Count.delta b θ B h = 0
  germ : ∃ T P τ ε, IsFirstReturnMap F Γ (onRay b A h) (A.symm.linear (b.δ,1)) T P τ ε ∧
      (fun t => coord h (Capture.shift (back b θ B) h t)) =ᶠ[𝓝 0] fun t => P (coord h t)
  multiplicity : limitCycleMultiplicity F Γ =
    returnMultiplicity (Capture.shift (back b θ B) h)

lemma Shared.on_section (s : Shared w F δ A c θ B) (hΓ : Γ ∈ periodicNear F δ) :
    OnSection w F A θ B Γ (input w A Γ) := by
  have p := s.hits Γ hΓ
  exact ⟨p.in_W s.ready,s.unique_hit hΓ,sub_eq_zero.mpr (p.fixed s.ready p.sample_hit).symm,
    s.first hΓ,s.order hΓ⟩

/-- One interval, with no central-height restriction, for all periodic
images in the prescribed two-sided Hausdorff neighborhood. If there are
no such images, the finite neck need not be passable. -/
theorem common_first_return :
    ∃ (b : Block) (w : Windows b) (G : Transfer), ∃ δ > 0, ∀ᶠ F in 𝓝 base,
      ∃ (A : Aff) (c : ℝ) (θ : Params), 0 < c ∧ F.pushforward A c = field θ ∧
        {h | Through b θ h} = Ioc (threshold b θ) b.top ∧
        IsOpen (W w θ) ∧ OrdConnected (W w θ) ∧
        counted F δ = periodicNear F δ ∧
        InjOn (input w A) (periodicNear F δ) ∧
        (∀ Γ ∈ periodicNear F δ, OnSection w F A θ (G θ) Γ (input w A Γ)) ∧
        ((periodicNear F δ).Nonempty →
          (neck θ).Passing ∧ StrictMonoOn (back b θ (G θ)) (W w θ) ∧
          I41.Count.AtMost (W w θ) (I41.Count.logSlope b θ (G θ)) 2 ∧
          I41.Count.AtMost (W w θ) (I41.Count.delta b θ (G θ)) 3 ∧
          ∀ h ∈ W w θ, onRay b A h ∈ sectionRay b A ∧
            onRay b A (back b θ (G θ) h) ∈ sectionRay b A ∧
            Traverse F (sectionRay b A) (onRay b A h) (onRay b A (back b θ (G θ) h))) := by
  obtain ⟨b,w,G,δ,hδ,h⟩ := exists_shared
  refine ⟨b,w,G,δ,hδ,?_⟩
  filter_upwards [h] with F hF
  obtain ⟨A,c,θ,s⟩ := hF
  have g := s.ready.good
  refine ⟨A,c,θ,s.speed,s.change,through_interval g,W_open w g,W_interval w g,
    s.counted_eq,s.injective,fun _ hΓ => s.on_section hΓ,fun hn => ?_⟩
  have r := s.actual hn
  obtain ⟨Γ,hΓ⟩ := hn
  exact ⟨(s.hits _ hΓ).passing s.ready,r.strict,r.slopes,r.count,
    fun _ hh => s.traverse ⟨Γ,hΓ⟩ hh⟩

end I41.Reduction
