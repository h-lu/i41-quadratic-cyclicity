module

public import I41.Reduction.Determinant
public import I41.Reduction.Affine

@[expose] public section

/-! Identification of the checked integer matrix with the derivative of
the actual parametrization ν L⁻¹Hθ(Lp+c) in the manuscript coordinates. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41.Reduction
open Circuit

def evaluate (p : Plane) : QuadField →ₗ[ℝ] Plane where
  toFun F := F.eval p
  map_add' F G := QuadField.eval_add F G p
  map_smul' r F := QuadField.eval_smul r F p

def values : QuadField →ₗ[ℝ] Data := LinearMap.pi fun i => evaluate (nodes i)
def representation (k : Data) := (field (parameters k)).pushforward (affineMap k).symm (scale k)

def undo (k : Data) (p : Plane) : Plane :=
  (((1+(k 2).2)*p.1-(k 2).1*p.2)/det k,
    ((1+(k 1).1)*p.2-(k 1).2*p.1)/det k)

lemma representation_eval {k : Data} (hk : det k ≠ 0) (p : Plane) :
    (representation k).eval p =
      scale k • undo k ((field (parameters k)).eval (act k p)) := by
  rw [representation,QuadField.pushforward_eval,show (affineMap k).symm.symm = affineMap k from rfl,(affine_spec hk _).1,
    affineMap,dite_eq_left hk]
  rfl

lemma representation_zero : representation 0 = origin := by
  apply QuadField.ext_of_eval_eq
  intro p
  rw [representation_eval (by simp [det]),parameters_zero,scale_zero,act_zero]
  simp [origin,undo,det]

lemma representation_balance {k : Data} (hk : det k ≠ 0) (p : Plane) :
    lin k ((representation k).eval p) = scale k • (field (parameters k)).eval (act k p) := by
  rw [← (affine_spec hk _).2,representation,QuadField.pushforward_eval,
    show (affineMap k).symm.symm = affineMap k from rfl,(affine_spec hk p).1,map_smul]
  congr 1
  exact (affineMap k).linear.apply_symm_apply _

lemma undo_d {f : Data → Plane} (hf : DifferentiableAt ℝ f 0) :
    DifferentiableAt ℝ (fun k => scale k • undo k (f k)) 0 := by
  unfold scale undo det
  fun_prop (disch := simp)

lemma representation_d : DifferentiableAt ℝ representation 0 := by
  have hv : Injective values := fun F G h => six fun i => congrFun h i
  obtain ⟨J,hJ⟩ := values.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hv)
  have h : DifferentiableAt ℝ (fun k => values (representation k)) 0 := by
    refine differentiableAt_pi.mpr fun i => ?_
    have ha : ContDiff ℝ (⊤ : ℕ∞) (fun k => act k (nodes i)) := by unfold act lin;fun_prop
    have hf : ContDiff ℝ (⊤ : ℕ∞) (fun k => (field (parameters k)).eval (act k (nodes i))) :=
      (QuadField.contDiff_eval _).comp (f:=fun k => (field (parameters k),act k (nodes i)))
        ((field_smooth.comp parameters_smooth).prodMk ha)
    refine (undo_d (hf.differentiable (by simp) _)).congr_of_eventuallyEq ?_
    exact nonsingular.mono fun _ hk => representation_eval hk.1 (nodes i)
  have hh := (J.toContinuousLinearMap.differentiableAt).comp _ h
  have he : J.toContinuousLinearMap ∘ (fun k => values (representation k)) = representation := by
    funext k
    exact congrArg (fun L : QuadField →ₗ[ℝ] QuadField => L (representation k)) hJ
  rw [he] at hh
  exact hh

def changeLM (k : Data) : Plane →ₗ[ℝ] Plane where
  toFun := changeL k
  map_add' p q := by apply Prod.ext <;> simp [changeL] <;> ring
  map_smul' t p := by apply Prod.ext <;> simp [changeL] <;> ring

lemma change_d (k : Data) {f : ℝ → Plane} {d : Plane} (h : HasDerivAt f d 0) :
    HasDerivAt (fun t : ℝ => lin (t • k) (f t)) (d + changeL k (f 0)) 0 := by
  have hu : HasDerivAt (fun t => changeL k (f t)) (changeL k d) 0 :=
    (changeLM k).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ h
  simp_rw [lin_line]
  exact (h.add ((hasDerivAt_id' (0:ℝ)).smul hu)).congr_deriv (by simp)

lemma representation_column (k : Data) (p : Plane) :
    (fderiv ℝ representation 0 k).eval p = column k p := by
  have ht : HasDerivAt (fun t : ℝ => t • k) k 0 :=
    ((hasDerivAt_id' (0:ℝ)).smul_const k).congr_deriv (one_smul _ _)
  have hf : HasDerivAt (fun t : ℝ => representation (t • k)) (fderiv ℝ representation 0 k) 0 := by
    have h := representation_d.hasFDerivAt
    rw [← zero_smul ℝ k] at h
    have hh := h.comp_hasDerivAt 0 ht
    simp only [zero_smul] at hh
    exact hh
  have hp : HasDerivAt (fun t : ℝ => (representation (t • k)).eval p)
      ((fderiv ℝ representation 0 k).eval p) 0 :=
    (evaluate p).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ hf
  have hl := (change_d k hp).sub (lin_d k (origin.eval p))
  simp only [zero_smul,representation_zero,add_sub_cancel_right] at hl
  have hh : (fun t : ℝ => balance origin (t • k) p) =ᶠ[𝓝 0]
      (fun t => lin (t • k) ((representation (t • k)).eval p) - lin (t • k) (origin.eval p)) := by
    have hs : Tendsto (fun t : ℝ => t • k) (𝓝 0) (𝓝 0) := by
      simpa only [zero_smul] using ht.continuousAt.tendsto
    filter_upwards [hs.eventually nonsingular] with t h
    rw [balance,representation_balance h.1]
  exact (hl.congr_of_eventuallyEq hh).unique (balance_d k p)

def ordering : Directions →ₗ[ℝ] Data where
  toFun := paper
  map_add' u v := by funext i;fin_cases i <;> rfl
  map_smul' t u := paper_smul t u

def parametrization (u : Directions) := QuadField.toFin (representation (paper u))

open Matrix in
set_option maxHeartbeats 650000 in
lemma jacobian_eq :
    LinearMap.toMatrix' (fderiv ℝ parametrization 0).toLinearMap = jacobian := by
  have h₀ : ordering.toContinuousLinearMap 0 = 0 := map_zero _
  have h := representation_d.hasFDerivAt
  rw [← h₀] at h
  have hf := h.comp 0 ordering.toContinuousLinearMap.hasFDerivAt
  have hg := QuadField.toFinCLE.toContinuousLinearMap.hasFDerivAt.comp 0 hf
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro u
  have hcol : fderiv ℝ representation 0 (paper u) =
      QuadField.toFin.symm (jacobian *ᵥ u) :=
    QuadField.ext_of_eval_eq fun p => (representation_column _ _).trans (column_coefficients _ _)
  have hd : fderiv ℝ parametrization 0 u =
      QuadField.toFin (fderiv ℝ representation 0 (paper u)) := by
    have h₁ := congrArg (fun D : Directions →L[ℝ] Directions => D u) hg.fderiv
    simp only [ContinuousLinearMap.comp_apply,h₀] at h₁
    exact h₁
  change fderiv ℝ parametrization 0 u = jacobian *ᵥ u
  rw [hd,hcol,LinearEquiv.apply_symm_apply]

theorem paper_determinant :
    (LinearMap.toMatrix' (fderiv ℝ parametrization 0).toLinearMap).det = 3 := by
  rw [jacobian_eq,determinant]

end I41.Reduction
