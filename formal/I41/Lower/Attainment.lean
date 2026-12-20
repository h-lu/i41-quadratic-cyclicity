module

public import I41.Lower.Shooting
public import I41.Lower.Coordinates

@[expose] public section

/-! Three simultaneous hyperbolic cycles of one actual field. This stage
does not yet estimate the two-sided distance to the marked graphic. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Lower

variable {h k ρ : ℝ}

lemma Chosen.transverse (H : Chosen h k) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ i : Fin 3, ∀ r ∈ Icc (left i) (right i),
      (tuned h).Trip k ρ r ∧ (tuned h).total k ρ r ≠ 0 := by
  refine eventually_all.mpr fun i => compact_uniform isCompact_Icc fun r hr => ?_
  let l := 𝓝[>] (0:ℝ) ×ˢ 𝓝[Icc (left i) (right i)] r
  have hρ : Tendsto (Prod.fst : ℝ × ℝ → ℝ) l (𝓝[>] 0) := tendsto_fst
  have hu : Tendsto (Prod.snd : ℝ × ℝ → ℝ) l (𝓝[Icc (left i) (right i)] r) := tendsto_snd
  have hu' := hu.mono_right nhdsWithin_le_nhds
  have hg := H.ready r (window_band i hr)
  have he : ∀ᶠ q in l, (tuned h).Ready k q.2 :=
    (hu.eventually self_mem_nhdsWithin).mono fun q hq => H.ready _ (window_band i hq)
  have hd : deriv (scaled h) r ≠ 0 :=
    abs_pos.mp ((by norm_num : (0:ℝ) < 1/100).trans_le (H.slopes i _ hr))
  have hn := logTarget_ne H.hh H.hm hg hd
  exact (hg.trip hρ hu' he).and ((hg.total_limit hρ hu').eventually_ne hn)

lemma Chosen.actual_brackets (H : Chosen h k) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), Brackets ((tuned h).shoot k ρ) := by
  unfold Brackets
  refine eventually_all.mpr fun i => ?_
  have hl := H.ready _ (window_band i (left_mem_Icc.mpr (window_range i).2.1.le))
  have hr := H.ready _ (window_band i (right_mem_Icc.mpr (window_range i).2.1.le))
  have h₁ := hl.shoot_limit tendsto_id tendsto_const_nhds
  have h₂ := hr.shoot_limit tendsto_id tendsto_const_nhds
  have hn := H.brackets i
  unfold scaled at hn
  rw [div_mul_div_comm] at hn
  have hp := H.hh
  have hx : model h (left i)*model h (right i) < 0 :=
    by simpa using (div_lt_iff₀ (by positivity : 0 < h^5*h^5)).mp hn
  have ht := h₁.mul h₂
  rw [target_eq H.hm,target_eq H.hm] at ht
  exact ht.eventually_lt_const hx

structure ThreeShots (h k ρ : ℝ) (r : Fin 3 → ℝ) : Prop where
  ordered : StrictMono r
  inside : ∀ i, r i ∈ Ioo (left i) (right i)
  trip : ∀ i, (tuned h).Trip k ρ (r i)
  closed : ∀ i, (tuned h).shoot k ρ (r i) = 0
  transverse : ∀ i, (tuned h).total k ρ (r i) ≠ 0

lemma Chosen.three_shots (H : Chosen h k) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∃ r, ThreeShots h k ρ r := by
  filter_upwards [H.transverse,H.actual_brackets] with ρ ht hb
  obtain ⟨r,hr,he⟩ := pick_roots hb fun i x hx =>
    (ht i x hx).1.shoot_cont.continuousWithinAt
  have hall := fun i => ht i (r i) (Ioo_subset_Icc_self (he i).1)
  exact ⟨r,hr,fun i => (he i).1,fun i => (hall i).1,fun i => (he i).2,fun i => (hall i).2⟩

variable {r : Fin 3 → ℝ}

lemma ThreeShots.band (H : ThreeShots h k ρ r) (i : Fin 3) : r i ∈ I41.Lower.band :=
  window_band i (Ioo_subset_Icc_self (H.inside i))

lemma ThreeShots.cycle (H : ThreeShots h k ρ r) (i : Fin 3) :
    IsPeriodicOrbit ((tuned h).field ρ) ((tuned h).picture k ρ (r i)) ∧
    IsHyperbolic ((tuned h).field ρ) ((tuned h).picture k ρ (r i)) ∧
    (tuned h).picture k ρ (r i) ∩ (tuned h).mark = {(tuned h).start k ρ (r i)} :=
  (H.trip i).hyperbolic (H.closed i) (H.transverse i)

lemma ThreeShots.distinct (H : ThreeShots h k ρ r) :
    Injective (fun i => (tuned h).picture k ρ (r i)) := by
  intro i j he
  have he' := congrArg (fun S => S ∩ (tuned h).mark) he
  simp only [(H.cycle i).2.2,(H.cycle j).2.2,singleton_eq_singleton_iff] at he'
  exact H.ordered.injective ((H.trip i).inj (H.trip j) he')

def images (h k ρ : ℝ) (r : Fin 3 → ℝ) (i : Fin 3) : Orbit :=
  original '' (tuned h).picture k ρ (r i)

lemma ThreeShots.original_cycles (H : ThreeShots h k ρ r) :
    Injective (images h k ρ r) ∧ ∀ i : Fin 3,
      IsPeriodicOrbit (back ((tuned h).field ρ)) (images h k ρ r i) ∧
      IsHyperbolic (back ((tuned h).field ρ)) (images h k ρ r i) :=
  ⟨original_injective H.distinct,fun i =>
    ⟨original_orbit (H.cycle i).1,original_hyperbolic (H.cycle i).2.1⟩⟩

theorem three_in_coefficient_neighbourhood (U : Set QuadField) (hU : U ∈ 𝓝 base) :
    ∃ F ∈ U, ∃ Γ : Fin 3 → Orbit, Injective Γ ∧
      ∀ i : Fin 3, IsPeriodicOrbit F (Γ i) ∧ IsHyperbolic F (Γ i) := by
  obtain ⟨h,⟨k,hk⟩,hv⟩ := (choose_common.and (back_near hU)).exists
  obtain ⟨ρ,⟨r,hr⟩,hf⟩ := (hk.three_shots.and hv).exists
  exact ⟨_,hf,images h k ρ r,hr.original_cycles⟩

end I41.Lower
