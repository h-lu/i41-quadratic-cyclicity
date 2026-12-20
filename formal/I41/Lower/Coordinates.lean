module

public import I41.Lower.Family

@[expose] public section

/-! The fixed coordinate change is exact, including the positive factor in time. -/
noncomputable section
open Set Real Filter Topology

namespace I41.Lower

def originalLinear : Plane ≃ₗ[ℝ] Plane where
  toFun u := (2*lam*u.1,4/3*u.2-2/3*u.1)
  invFun v := (3/2*lam*v.1,3/4*lam*v.1+3/4*v.2)
  left_inv u := by
    ext <;> dsimp
    · linear_combination 3*u.1*lam_sq
    · linear_combination 3/2*u.1*lam_sq
  right_inv v := by
    ext <;> dsimp
    · linear_combination 3*v.1*lam_sq
    · ring
  map_add' u v := by ext <;> dsimp <;> ring
  map_smul' a u := by ext <;> simp <;> ring

def original : Plane ≃ᵃ[ℝ] Plane := originalLinear.toAffineEquiv

def back (F : QuadField) := F.pushforward original (2*lam)

lemma original_apply (x y : ℝ) :
    original (x,y) = (2*lam*x,4/3*y-2/3*x) := rfl

lemma back_canonical : back (canonical 1) = base := by
  apply QuadField.ext_of_eval_eq
  intro p
  obtain ⟨⟨x,y⟩,rfl⟩ := original.surjective p
  rw [back,QuadField.pushforward_eval,AffineEquiv.symm_apply_apply,
    canonical_eval,original_apply,eval_base]
  apply Prod.ext
  · change 2*lam*(2*lam*(x-y+x^2)) = _
    dsimp
    linear_combination (2*x-4*y)*lam_sq
  · change 2*lam*(4/3*(1*x+x^2+x*y)-2/3*(x-y+x^2)) = _
    dsimp
    linear_combination -8*lam*x^2*lam_sq

def curve (c x : ℝ) : Plane := (x,(x^2-c)/2)

lemma original_curve (x : ℝ) :
    original (curve 1 x) = (2*lam*x,parabola (2*lam*x)) := by
  rw [curve, original_apply]
  refine Prod.ext rfl ?_
  dsimp [parabola]
  linear_combination (-2*x^2+2*x+1/2)*lam_sq

lemma original_curve_range :
    range (fun x => poincareEmbed (original (curve 1 x))) = range arc := by
  ext u
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨2*lam*x,by simp only [original_curve, arc]⟩
  · rintro ⟨x,rfl⟩
    refine ⟨x/(2*lam),?_⟩
    simp only [original_curve,mul_div_cancel₀ x (show 2*lam ≠ 0 by have := lam_pos; positivity)]
    rfl

lemma original_curve_closure :
    closure (range (fun x => poincareEmbed (original (curve 1 x)))) = graphic := by
  rw [original_curve_range,graphic_eq]

lemma original_orbit {F : QuadField} {Γ : Orbit} (ho : IsPeriodicOrbit F Γ) :
    IsPeriodicOrbit (back F) (original '' Γ) :=
  (QuadField.isPeriodicOrbit_pushforward (mul_pos (by norm_num) lam_pos)).mpr ho

lemma original_hyperbolic {F : QuadField} {Γ : Orbit} (hh : IsHyperbolic F Γ) :
    IsHyperbolic (back F) (original '' Γ) :=
  (QuadField.isHyperbolic_pushforward (mul_pos (by norm_num) lam_pos) F Γ).mpr hh

lemma original_injective {Γ : Fin 3 → Orbit} (hi : Function.Injective Γ) :
    Function.Injective (fun i => original '' Γ i) :=
  fun _ _ he => hi (Set.image_injective.mpr original.injective he)

lemma back_near {U : Set QuadField} (hU : U ∈ 𝓝 base) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ ρ in 𝓝[>] (0:ℝ), back ((tuned h).field ρ) ∈ U := by
  have hc : Continuous back := QuadField.continuous_pushforward _ _
  rw [← back_canonical] at hU
  exact family_near (hc.continuousAt.preimage_mem_nhds hU)

end I41.Lower
