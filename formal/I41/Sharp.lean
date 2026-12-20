module

public import I41.Lower.Convergence

@[expose] public section

/-! The attainment half of v4 Theorem 1.1 in the original coordinates. -/
noncomputable section
open Set Filter Topology Real Function Metric
namespace I41.Lower

lemma translate_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ T, dist (sample (tuned h).c t) (sample 1 t) < ε := by
  refine compact_uniform isCompact_Icc fun t _ => ?_
  have ht := (tendsto_snd (f := 𝓝[>] (0:ℝ)) (g := 𝓝[T] t)).mono_right nhdsWithin_le_nhds
  have h₁ := sample_limit (tuned_c_lim.comp tendsto_fst) ht
  have h₂ := sample_limit (tendsto_const_nhds (x := (1:ℝ))) ht
  have hd := h₁.dist h₂
  rw [dist_self] at hd
  exact hd.eventually_lt_const hε

lemma Plan.Close.hausdorff {S : Orbit} {c ε : ℝ} (h : Plan.Close S c ε)
    (hε : 0 < ε) (hc : ∀ t ∈ T, dist (sample c t) (sample 1 t) < ε) :
    distanceToGraphic (original '' S) ≤ ε+ε := by
  rw [distanceToGraphic,← sample_graphic,image_image]
  refine hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨t,ht,hd⟩ := h.1 x hx
    exact ⟨sample 1 t,mem_image_of_mem _ ht,
      (dist_triangle (seen x) (sample c t) _).trans (add_le_add hd.le (hc t ht).le)⟩
  · rintro _ ⟨t,ht,rfl⟩
    obtain ⟨x,hx,hd⟩ := h.2 t ht
    refine ⟨seen x,⟨x,hx,rfl⟩,?_⟩
    rw [dist_comm]
    exact (dist_triangle (seen x) (sample c t) _).trans (add_le_add hd.le (hc t ht).le)

lemma Chosen.close_uniform {h k ε : ℝ} (H : Chosen h k) (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ r ∈ band,
      Plan.Close ((tuned h).picture k ρ r) (tuned h).c ε := by
  refine compact_uniform isCompact_Icc fun r hr => ?_
  exact (H.ready r hr).both tendsto_fst (tendsto_snd.mono_right nhdsWithin_le_nhds) hε

theorem attain_family (U : Set QuadField) (hU : U ∈ 𝓝 base) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ k, Chosen h k ∧
      ∀ᶠ ρ in 𝓝[>] (0:ℝ), back ((tuned h).field ρ) ∈ U ∧
        ∃ r : Fin 3 → ℝ, ThreeShots h k ρ r ∧
          ∀ i, distanceToGraphic (images h k ρ r i) < δ := by
  have hε : 0 < δ/3 := by positivity
  filter_upwards [choose_common,back_near hU,translate_small hε] with h hh hu hnear
  obtain ⟨k,hk⟩ := hh
  refine ⟨k,hk,?_⟩
  filter_upwards [hu,hk.three_shots,hk.close_uniform hε] with ρ hv he hc
  obtain ⟨r,hr⟩ := he
  exact ⟨hv,r,hr,fun i =>
    ((hc _ (hr.band i)).hausdorff hε hnear).trans_lt (by linarith)⟩

end I41.Lower

namespace I41
open Lower

/-- A simultaneous realization by one actual real quadratic field in every
coefficient neighbourhood and with arbitrary two-sided spherical tolerance. -/
theorem sharp : Sharp := by
  intro U hU δ hδ
  obtain ⟨h,k,_,hρ⟩ := (attain_family U hU δ hδ).exists
  obtain ⟨ρ,hF,r,hr,hd⟩ := hρ.exists
  obtain ⟨hi,hc⟩ := hr.original_cycles
  exact ⟨_,hF,images h k ρ r,hi,fun i => ⟨(hc i).1,(hc i).2,hd i⟩⟩

end I41
