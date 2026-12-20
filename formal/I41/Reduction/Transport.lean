module

public import I41.Reduction.Affine
public import I41.Capture.Clip

@[expose] public section

/-! Uniform transport of both inclusions on the closed upper hemisphere.
First apply the fixed linear transformation. Then use the moving affine
map from the implicit equation, uniformly close to the identity. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41.Reduction
open Circuit Capture

lemma action_cont (A : Aff) : Continuous (poincareAction A) := by
  have hu : Continuous (fun u : PoincareDisc => A.linear (u.val 0,u.val 1)+u.val 2 • A (0,0)) :=
    (A.linear.toContinuousLinearEquiv.continuous.comp
      ((continuous_coord 0).prodMk (continuous_coord 1))).add ((continuous_coord 2).smul continuous_const)
  have hv : Continuous (poincareActionVec A) := by
    unfold poincareActionVec
    exact (show Continuous (fun p : Plane × ℝ => vec3 p.1.1 p.1.2 p.2) by
      fun_prop).comp (hu.prodMk (continuous_coord 2))
  have hn := hv.norm.inv₀ (fun u => norm_ne_zero_iff.mpr (poincareActionVec_ne_zero A u))
  have hc : Continuous (fun u => (poincareAction A u).val) := hn.smul hv
  have hs : Continuous (fun u => PoincareDisc.toSphereSubHomeomorph (poincareAction A u)) :=
    hc.subtype_mk _
  exact PoincareDisc.toSphereSubHomeomorph.symm.continuous.comp hs

def originalMark (x : ℝ) := poincareEmbed (Lower.original (Lower.curve 1 x))
def fixed := Lower.original.symm
def canonicalize (F : QuadField) := F.pushforward fixed (2*lam)⁻¹

lemma canonicalize_cont : Continuous canonicalize := QuadField.continuous_pushforward _ _
lemma canonicalize_base : canonicalize base = origin := by
  have h := mul_pos two_pos lam_pos
  rw [canonicalize,← Lower.back_canonical,Lower.back,fixed,QuadField.pushforward_comp,
    AffineEquiv.self_trans_symm,inv_mul_cancel₀ h.ne',QuadField.pushforward_id,origin,field_center]

lemma mark_fixed (x : ℝ) : poincareAction fixed (originalMark x) = mark x := by
  rw [originalMark,poincareAction_poincareEmbed,fixed,AffineEquiv.symm_apply_apply];rfl

lemma original_mem (x : ℝ) : originalMark x ∈ graphic := by
  rw [← Lower.original_curve_closure]
  exact subset_closure (mem_range_self x)

variable {F : QuadField} {Γ : Orbit} {ε δ : ℝ}

lemma near_original (p : IsPeriodicOrbit F Γ) (hd : distanceToGraphic Γ < δ) :
    (∀ q ∈ Γ, ∃ x, dist (poincareEmbed q) (originalMark x) < 2*δ) ∧
    (∀ x, ∃ q ∈ Γ, dist (poincareEmbed q) (originalMark x) < δ) := by
  obtain ⟨h₁,h₂⟩ := hausdorff_inclusions p hd
  refine ⟨fun q hq => ?_,fun x => h₂ _ (original_mem x)⟩
  obtain ⟨v,hv,he⟩ := h₁ _ hq
  have hδ := dist_nonneg.trans_lt he
  rw [← Lower.original_curve_closure] at hv
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := Metric.mem_closure_iff.mp hv δ hδ
  refine ⟨x,(dist_triangle _ v _).trans_lt ?_⟩
  unfold originalMark
  linarith only [he,hx]

lemma fixed_transport (hε : 0 < ε) :
    ∃ δ > 0, ∀ F Γ, IsPeriodicOrbit F Γ → distanceToGraphic Γ < δ → Near ε (fixed '' Γ) := by
  obtain ⟨d,hd,H⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (action_cont fixed)) ε hε
  refine ⟨d/2,half_pos hd,fun F Γ p h => ?_⟩
  obtain ⟨h₁,h₂⟩ := near_original p h
  constructor
  · rintro _ ⟨q,hq,rfl⟩
    obtain ⟨x,hx⟩ := h₁ _ hq
    refine ⟨x,?_⟩
    rw [← poincareAction_poincareEmbed,← mark_fixed]
    exact H (by linarith only [hx])
  · intro x
    obtain ⟨q,hq,hx⟩ := h₂ x
    refine ⟨_,mem_image_of_mem _ hq,?_⟩
    rw [← poincareAction_poincareEmbed,← mark_fixed]
    exact H (hx.trans (half_lt_self hd))

lemma moving_transport (hε : 0 < ε) :
    ∀ᶠ k in 𝓝 (0:Data), ∀ Γ, Near (ε/2) Γ → Near ε (affineMap k '' Γ) := by
  filter_upwards [affine_uniform (half_pos hε)] with k hk Γ p
  constructor
  · rintro _ ⟨q,hq,rfl⟩
    obtain ⟨x,hx⟩ := p.forward q hq
    exact ⟨x,(dist_triangle _ (poincareEmbed q) _).trans_lt (by linarith only [hx,hk q])⟩
  · intro x
    obtain ⟨q,hq,hx⟩ := p.reverse x
    exact ⟨_,mem_image_of_mem _ hq,(dist_triangle _ (poincareEmbed q) _).trans_lt
      (by linarith only [hx,hk q])⟩

end I41.Reduction
