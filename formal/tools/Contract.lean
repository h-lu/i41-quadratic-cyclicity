module

public import I41.Local

@[expose] public section

/-! An external user's check of the public statements. The coefficient
vector, the original differential equation and both distance inequalities
are written out here. This file is never imported by the development. -/

noncomputable section
open Set Filter Topology Metric Function
namespace I41.Review

abbrev Vector12 := Fin 12 → ℝ

def a₀ : Vector12 :=
  ![0, 1 / Real.sqrt 3, -1, 1, 0, 0, 0, 1, 1 / Real.sqrt 3, 2 * (1 / Real.sqrt 3), 1, 0]

def vector (a : Vector12) (p : Plane) : Plane :=
  (a 0 + a 1*p.1 + a 2*p.2 + a 3*p.1^2 + a 4*p.1*p.2 + a 5*p.2^2,
   a 6 + a 7*p.1 + a 8*p.2 + a 9*p.1^2 + a 10*p.1*p.2 + a 11*p.2^2)

def marked : Set PoincareDisc :=
  let l := 1 / Real.sqrt 3
  let branch := fun x : ℝ => poincareEmbed (x, x^2/2 - l*x - (1+l^2)/2)
  closure (branch '' Iio (-2*l)) ∪ closure (branch '' Ioi (-2*l))

def periodic (a : Vector12) (Γ : Orbit) : Prop :=
  ∃ γ : ℝ → Plane, ∃ T > 0,
    (∀ t, HasDerivAt γ (vector a (γ t)) t) ∧
    (∀ t, γ (t+T) = γ t) ∧ Γ = range γ ∧ ∃ t, γ t ≠ γ 0

def selected (a : Vector12) (δ : ℝ) : Set Orbit :=
  {Γ | periodic a Γ ∧ (∀ z ∈ Γ, ∃ p ∈ marked, dist (poincareEmbed z) p < δ) ∧
    (∀ p ∈ marked, ∃ z ∈ Γ, dist (poincareEmbed z) p < δ)}

def system (a : Vector12) := QuadField.toFinCLE.symm a

lemma vector_eq (a : Vector12) (p : Plane) : (system a).eval p = vector a p := rfl
lemma origin : system a₀ = base := rfl
lemma marks : marked = graphic := rfl

lemma selected_eq (a : Vector12) (δ : ℝ) :
    selected a δ = Reduction.periodicNear (system a) δ := by
  ext Γ
  constructor
  · rintro ⟨h,k⟩
    have hp : IsPeriodicOrbit (system a) Γ := h
    exact ⟨hp,(hausdorff_iff hp).mpr k⟩
  · rintro ⟨h,k⟩
    exact ⟨h,(hausdorff_iff h).mp k⟩

/-- Uniform over an actual open box in all twelve coefficients. Even
when selecting *all* nonconstant periodic images, every image is
isolated. One may choose a different physical return germ per image. -/
theorem upper :
    ∃ r > 0, ∃ δ₀ > 0, ∀ a : Vector12, (∀ i, |a i - a₀ i| < r) →
      ∀ δ ∈ Ioc 0 δ₀, (selected a δ).encard ≤ 3 ∧
        (∀ Γ ∈ selected a δ, IsLimitCycle (system a) Γ ∧
          ∃ U : Set Plane, IsOpen U ∧ Γ ⊆ U ∧
            ∀ Δ, periodic a Δ → (Δ ∩ U).Nonempty → Δ = Γ) ∧
        ∀ (s : Finset Orbit) (P : Orbit → ℝ → ℝ),
          (∀ Γ ∈ s, Γ ∈ selected a δ ∧ ∃ p n T τ ε,
            IsFirstReturnMap (system a) Γ p n T (P Γ) τ ε) →
            (∑ Γ ∈ s, sInf {m : ℕ∞ | ∃ j : ℕ, (j : ℕ∞) = m ∧
              iteratedDeriv j (fun u => P Γ u - u) 0 ≠ 0}) ≤ 3 := by
  obtain ⟨b,w,G,d,hd,h⟩ := Reduction.exists_shared
  have hc : Tendsto system (𝓝 a₀) (𝓝 base) := by
    rw [← origin]
    exact QuadField.toFinCLE.symm.continuous.tendsto a₀
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp (hc.eventually h)
  refine ⟨r,hr,d,hd,fun a ha δ hδ => ?_⟩
  have had : dist a a₀ < r := (dist_pi_lt_iff hr).mpr (by simpa [Real.dist_eq] using ha)
  obtain ⟨A,c,θ,q⟩ := hh had
  have v := q.shrink hδ.2
  rw [selected_eq,← v.counted_eq]
  refine ⟨(n_le_multiplicityCount _ _).trans v.bound,
    fun _ hΓ => ⟨hΓ.1,(meeting_iff_limit.mpr hΓ.1).2⟩,fun s P hp => ?_⟩
  have hin : ∀ Γ ∈ s, IsLimitCycle (system a) Γ ∧ distanceToGraphic Γ < δ :=
    fun Γ hΓ => (hp Γ hΓ).1
  have hs : (∑ Γ ∈ s, limitCycleMultiplicity (system a) Γ) ≤ 3 := by
    apply le_trans _ v.bound
    apply le_iSup_of_le s
    apply le_iSup_of_le hin
    exact le_rfl
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hs
  intro Γ hΓ
  obtain ⟨_,p,n,T,τ,ε,hP⟩ := hp Γ hΓ
  exact (limitCycleMultiplicity_eq_returnMultiplicity hP).symm

/-- The coefficient vector is chosen before the three distinct images.
Hyperbolicity is tested on genuine first-return maps at every point. -/
theorem attainable :
    ∀ r > 0, ∀ δ > 0, ∃ a : Vector12, (∀ i, |a i - a₀ i| < r) ∧
      ∃ Γ : Fin 3 → Orbit, Injective Γ ∧ ∀ j, Γ j ∈ selected a δ ∧
        IsLimitCycle (system a) (Γ j) ∧ MeetingIsolated (system a) (Γ j) ∧
        ∀ p ∈ Γ j, ∃ n T P τ ε,
          IsFirstReturnMap (system a) (Γ j) p n T P τ ε ∧
          0 < deriv P 0 ∧ |deriv P 0| ≠ 1 := by
  intro r hr δ hδ
  have hc : Tendsto QuadField.toFinCLE (𝓝 base) (𝓝 a₀) :=
    QuadField.toFinCLE.continuous.tendsto base
  obtain ⟨F,hF,Γ,hi,hΓ⟩ := sharp _ (hc (ball_mem_nhds a₀ hr)) δ hδ
  have ha : dist (QuadField.toFinCLE F) a₀ < r := hF
  refine ⟨QuadField.toFinCLE F,by simpa [Real.dist_eq] using (dist_pi_lt_iff hr).mp ha,
    Γ,hi,fun j => ?_⟩
  rw [selected_eq, system, ContinuousLinearEquiv.symm_apply_apply]
  obtain ⟨hp,hh,hd⟩ := hΓ j
  have hl := hyperbolic_is_limit hp hh
  refine ⟨⟨hp,hd⟩,hl,meeting_iff_limit.mpr hl,fun p h => ?_⟩
  obtain ⟨n,T,P,τ,ε,hP⟩ := exists_isFirstReturnMap_of_periodicOrbit hp h
  refine ⟨n,T,P,τ,ε,hP,?_⟩
  rw [← floquetMultiplier_eq_deriv hP,abs_of_pos (floquetMultiplier_pos hp)]
  exact ⟨floquetMultiplier_pos hp,hh⟩

open Circuit I41.Finite I41.Reduction I41.Count

/-- If the finite part is blocked there are no nearby periodic images.
In the open case the positive-time first hits hold on all of W, even
when there are no nearby cycles. -/
theorem physical_alternatives :
    ∃ (b : Block) (w : Windows b) (G : Transfer), ∃ δ > 0,
      ∀ᶠ F in 𝓝 base, ∃ (A : Aff) (c : ℝ) (θ : Params),
        0 < c ∧ F.pushforward A c = field θ ∧
        {h | ClosedThrough b θ h} = Ioc (threshold b θ) b.top ∧
        W w θ = {h | ClosedThrough b θ h ∧ h ∈ interior w.plus.big ∧
          exitHeight b θ h ∈ interior w.minus.big} ∧
        IsOpen (W w θ) ∧ OrdConnected (W w θ) ∧
        (∀ Γ ∈ periodicNear F δ, OnSection w F A θ (G θ) Γ (input w A Γ)) ∧
        ((¬(neck θ).Passing ∧ periodicNear F δ = ∅) ∨
          ((neck θ).Passing ∧ StrictMonoOn (back b θ (G θ)) (W w θ) ∧
           SumOfOrders (W w θ) (logSlope b θ (G θ)) 2 ∧
           SumOfOrders (W w θ) (I41.Count.delta b θ (G θ)) 3 ∧
           ∀ h ∈ W w θ,
             (I41.Count.delta b θ (G θ) h = 0 ↔
               ∃! Γ, IsLimitCycle F Γ ∧ Γ ∩ sectionRay b A = {onRay b A h}) ∧
             onRay b A h ∈ sectionRay b A ∧
             onRay b A (back b θ (G θ) h) ∈ sectionRay b A ∧
             ∃ T > 0, ∃ γ : ℝ → Plane,
               γ 0 = onRay b A h ∧ γ T = onRay b A (back b θ (G θ) h) ∧
               (∀ t ∈ Icc 0 T, HasDerivWithinAt γ (F.eval (γ t)) (Icc 0 T) t) ∧
               ∀ t ∈ Ioo 0 T, γ t ∉ sectionRay b A)) := by
  obtain ⟨b,w,G,δ,hδ,h⟩ := exists_shared
  refine ⟨b,w,G,δ,hδ,?_⟩
  filter_upwards [h] with F H
  obtain ⟨A,c,θ,s⟩ := H
  have g := s.ready.good
  refine ⟨A,c,θ,s.speed,s.change,?_,?_,W_open w g,W_interval w g,
    fun _ hΓ => s.on_section hΓ,?_⟩
  · rw [← through_interval g]
    exact Set.ext fun _ => (through_closed_iff g).symm
  · ext h
    simp only [W,mem_ofPred_eq,through_closed_iff g,Face.big_interior]
  by_cases hp : (neck θ).Passing
  · have q := s.ready.passing hp
    refine Or.inr ⟨hp,q.strict,q.slopes.sum_of_orders,q.count.sum_of_orders,fun h hh => ?_⟩
    obtain ⟨_,T,hT,γ,h₀,h₁,_,_,hγ,hn,_⟩ := pull_traverse s.speed s.change (q.traverse hh)
    exact ⟨zero_iff_unique_orbit s.speed s.change q hh,
      mem_image_of_mem _ (q.starts hh),mem_image_of_mem _ (q.ends hh),
      T,hT,γ,h₀,h₁,hγ,hn⟩
  · left
    exact ⟨hp,eq_empty_iff_forall_notMem.mpr fun Γ hΓ => hp ((s.hits Γ hΓ).passing s.ready)⟩

/-- Proposition 3.1 with the C³ closure conditions exposed. -/
theorem closure_bound :
    ∃ d > 0, ∀ b : Block, b.δ ≤ d →
      let w := referenceWindows b
      ∀ C : ℝ, ∃ r > 0, ∃ β > 0, ∀ θ : Params, ‖θ-Circuit.center‖ < r →
        ∀ B : ℝ → ℝ,
          (∃ U, IsOpen U ∧ w.minus.big ⊆ U ∧ ContDiffOn ℝ 3 B U) →
          (∀ u ∈ w.minus.big, 0 < deriv B u ∧ deriv B u ≤ β) →
          (∀ u ∈ w.minus.big, |deriv (fun t => Real.log (deriv B t)) u| +
            |deriv (deriv (fun t => Real.log (deriv B t))) u| ≤ C) →
          SumOfOrders (W w θ)
            (fun h => Real.log (deriv B (exitHeight b θ h) * deriv (exitHeight b θ) h)) 2 ∧
          SumOfOrders (W w θ) (fun h => h - B (exitHeight b θ h)) 3 := by
  obtain ⟨d,hd,H⟩ := reference_orders
  refine ⟨d,hd,fun b hb C => ?_⟩
  obtain ⟨r,hr,β,hβ,h⟩ := H b hb C
  exact ⟨r,hr,β,hβ,fun θ hθ B hu hs hl => (h θ hθ B ⟨hu,hs,hl⟩).2.2.2⟩

end I41.Review

#print axioms I41.Review.upper
#print axioms I41.Review.attainable
#print axioms I41.Review.physical_alternatives
#print axioms I41.Review.closure_bound
