module

public import I41.Reduction.Upper

@[expose] public section

/-! Push complete finite-time flights through a change of space and
speed, keeping the first-intersection condition. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41.Reduction
open Circuit Capture I41.Finite

variable {F : QuadField} {A : Aff} {c : ℝ} {Q : Set Plane} {x y : Plane}

theorem push_traverse (hc : 0 < c) (p : Traverse F Q x y) :
    Traverse (F.pushforward A c) (A '' Q) (A x) (A y) := by
  obtain ⟨_,d,hd,γ,hx,hy,_,_,hD,hQ,_⟩ := p
  let u := fun t : ℝ => A (γ (c*t))
  have hm : MapsTo (fun t : ℝ => c*t) (Icc 0 (d/c)) (Icc 0 d) :=
    fun _ ht => ⟨mul_nonneg hc.le ht.1,(le_div_iff₀' hc).mp ht.2⟩
  refine ⟨u '' Icc 0 (d/c),d/c,div_pos hd hc,u,by simp [u,hx],
    by simp [u,mul_div_cancel₀ _ hc.ne',hy],rfl,subset_univ _,?_,?_,by simp⟩
  · intro t ht
    have he : HasDerivAt (fun s : ℝ => c*s) c t := by simpa using (hasDerivAt_id t).const_mul c
    have hγ := (hD _ (hm ht)).scomp t he.hasDerivWithinAt hm
    have ha := (QuadField.hasFDerivAt_affineEquiv A _).comp_hasDerivWithinAt t hγ
    unfold u
    rw [QuadField.pushforward_eval,AffineEquiv.symm_apply_apply,← map_smul]
    exact ha
  · intro t ht
    rintro ⟨q,hq,h⟩
    exact hQ (c*t) ⟨mul_pos hc ht.1,(lt_div_iff₀' hc).mp ht.2⟩ (A.injective h ▸ hq)

lemma undo_field {θ : Params} (hc : 0 < c) (he : F.pushforward A c = field θ) :
    (field θ).pushforward A.symm c⁻¹ = F := by
  rw [← he,QuadField.pushforward_comp,AffineEquiv.self_trans_symm,
    inv_mul_cancel₀ hc.ne',QuadField.pushforward_id]

lemma pull_first {θ : Params} {Γ : Orbit} {p v : Plane} {T e : ℝ} {P τ : ℝ → ℝ}
    (hc : 0 < c) (he : F.pushforward A c = field θ)
    (hp : IsFirstReturnMap (field θ) (A '' Γ) p v T P τ e) :
    IsFirstReturnMap F Γ (A.symm p) (A.symm.linear v) (T/c⁻¹) P (fun t => τ t/c⁻¹) e := by
  have hh := QuadField.isFirstReturnMap_pushforward (A:=A.symm) (inv_pos.mpr hc) hp
  have hi : LeftInverse A.symm A := A.symm_apply_apply
  rw [undo_field hc he,hi.image_image] at hh
  exact hh

lemma pull_traverse {θ : Params} (hc : 0 < c) (he : F.pushforward A c = field θ)
    (p : Traverse (field θ) Q x y) :
    Traverse F (A.symm '' Q) (A.symm x) (A.symm y) := by
  have h := push_traverse (A:=A.symm) (inv_pos.mpr hc) p
  rw [undo_field hc he] at h
  exact h

end I41.Reduction
