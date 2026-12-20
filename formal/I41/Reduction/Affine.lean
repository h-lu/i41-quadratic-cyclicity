module

public import I41.Reduction.Linearization

@[expose] public section

/-! The six equations are equivalent to an affine change of coordinates
and a positive change of speed on the whole plane. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41.Reduction
open Circuit

def det (k : Data) := (1+(k 1).1)*(1+(k 2).2)-(k 2).1*(k 1).2

def linear (k : Data) (h : det k ≠ 0) : Plane ≃ₗ[ℝ] Plane where
  toFun := lin k
  invFun p := (((1+(k 2).2)*p.1-(k 2).1*p.2)/det k,
    ((1+(k 1).1)*p.2-(k 1).2*p.1)/det k)
  left_inv p := by
    apply Prod.ext <;> simp only [lin] <;> rw [div_eq_iff h] <;> unfold det <;> ring
  right_inv p := by
    apply Prod.ext <;> simp only [lin] <;> field_simp <;> unfold det <;> ring
  map_add' p q := by apply Prod.ext <;> simp [lin] <;> ring
  map_smul' c p := by apply Prod.ext <;> simp [lin] <;> ring

def affineMap (k : Data) : Aff :=
  if h : det k ≠ 0 then
    (linear k h).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ Plane (k 0))
  else AffineEquiv.refl _ _

lemma affine_spec {k : Data} (h : det k ≠ 0) (p : Plane) :
    affineMap k p = act k p ∧ (affineMap k).linear p = lin k p := by
  rw [affineMap,dite_eq_left h]
  exact ⟨rfl,rfl⟩

lemma nonsingular : ∀ᶠ k in 𝓝 (0:Data), det k ≠ 0 ∧ 0 < scale k := by
  have h : Continuous det := by unfold det;fun_prop
  exact ((h.continuousAt (x:=0)).eventually_ne (by norm_num [det])).and
    ((scale_cont.tendsto 0).eventually_const_lt (by rw [scale_zero];norm_num))

lemma affine_close (p : Plane) :
    Tendsto (fun k => affineMap k p) (𝓝 0) (𝓝 p) ∧
      Tendsto (fun k => (affineMap k).linear p) (𝓝 0) (𝓝 p) := by
  have h := nonsingular.mono fun _ h => affine_spec h.1 p
  have ha := (act_cont p).tendsto 0
  have hl := (lin_cont p).tendsto 0
  rw [act_zero] at ha
  rw [lin_zero] at hl
  exact ⟨ha.congr' (h.mono fun _ h => h.1.symm),hl.congr' (h.mono fun _ h => h.2.symm)⟩

lemma equation_field {F : QuadField} {k : Data} (h : det k ≠ 0) (he : equations (F,k) = 0) :
    F = (field (parameters k)).pushforward (affineMap k).symm (scale k) := by
  apply six
  intro i
  have hh : scale k • (field (parameters k)).eval (act k (nodes i)) = lin k (F.eval (nodes i)) :=
    sub_eq_zero.mp (congrFun he i)
  rw [QuadField.pushforward_eval,show (affineMap k).symm.symm = affineMap k from rfl,(affine_spec h _).1,← map_smul,hh,
    ← (affine_spec h _).2]
  exact ((affineMap k).linear.symm_apply_apply _).symm

lemma transformed {F : QuadField} {k : Data} (h : det k ≠ 0) (hv : 0 < scale k)
    (he : equations (F,k) = 0) :
    F.pushforward (affineMap k) (scale k)⁻¹ = field (parameters k) := by
  rw [equation_field h he,QuadField.pushforward_comp,AffineEquiv.symm_trans_self,
    inv_mul_cancel₀ hv.ne',QuadField.pushforward_id]

lemma affine_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in 𝓝 (0:Data), ∀ p, dist (poincareEmbed (affineMap k p)) (poincareEmbed p) < ε := by
  filter_upwards [tendsto_poincareAction_uniform (A:=affineMap)
    (affine_close _).1 (affine_close _).2 (affine_close _).2 ε he] with k hk p
  rw [← poincareAction_poincareEmbed]
  exact hk _

end I41.Reduction
