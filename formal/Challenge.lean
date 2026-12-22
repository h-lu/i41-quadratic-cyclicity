module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Data.Set.Card

/-! Exact public I41 Theorem 1.1 and page-3 multiplicity/stability consequences. -/
@[expose] public section

section
noncomputable section
open Filter Topology Set Metric
namespace I41
/-- 2D determinant of two planar vectors `u, v : ℝ × ℝ`. -/
def det2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- The space `𝒬 = ℝ¹²` of real planar quadratic vector fields of degree at most two. -/
structure QuadField where
  p00 : ℝ
  p10 : ℝ
  p01 : ℝ
  p20 : ℝ
  p11 : ℝ
  p02 : ℝ
  q00 : ℝ
  q10 : ℝ
  q01 : ℝ
  q20 : ℝ
  q11 : ℝ
  q02 : ℝ

namespace QuadField

-- Extensionality by structure cases, avoiding a module-private matcher name.
@[ext] theorem ext {x y : QuadField} :
    x.p00 = y.p00 →
    x.p10 = y.p10 →
    x.p01 = y.p01 →
    x.p20 = y.p20 →
    x.p11 = y.p11 →
    x.p02 = y.p02 →
    x.q00 = y.q00 →
    x.q10 = y.q10 →
    x.q01 = y.q01 →
    x.q20 = y.q20 →
    x.q11 = y.q11 →
    x.q02 = y.q02 → x = y := by
  cases x
  cases y
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  cases h0
  cases h1
  cases h2
  cases h3
  cases h4
  cases h5
  cases h6
  cases h7
  cases h8
  cases h9
  cases h10
  cases h11
  rfl

instance : Zero QuadField where
  zero := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

instance : Add QuadField where
  add X Y := ⟨X.p00 + Y.p00, X.p10 + Y.p10, X.p01 + Y.p01, X.p20 + Y.p20, X.p11 + Y.p11, X.p02 + Y.p02,
    X.q00 + Y.q00, X.q10 + Y.q10, X.q01 + Y.q01, X.q20 + Y.q20, X.q11 + Y.q11, X.q02 + Y.q02⟩

instance : Neg QuadField where
  neg X := ⟨-X.p00, -X.p10, -X.p01, -X.p20, -X.p11, -X.p02,
    -X.q00, -X.q10, -X.q01, -X.q20, -X.q11, -X.q02⟩

instance : Sub QuadField where
  sub X Y := ⟨X.p00 - Y.p00, X.p10 - Y.p10, X.p01 - Y.p01, X.p20 - Y.p20, X.p11 - Y.p11, X.p02 - Y.p02,
    X.q00 - Y.q00, X.q10 - Y.q10, X.q01 - Y.q01, X.q20 - Y.q20, X.q11 - Y.q11, X.q02 - Y.q02⟩

instance : SMul ℝ QuadField where
  smul c X := ⟨c * X.p00, c * X.p10, c * X.p01, c * X.p20, c * X.p11, c * X.p02,
    c * X.q00, c * X.q10, c * X.q01, c * X.q20, c * X.q11, c * X.q02⟩

instance : AddCommGroup QuadField where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℝ QuadField where
  one_smul a := by ext <;> exact one_mul _
  mul_smul r s a := by ext <;> exact mul_assoc _ _ _
  smul_zero r := by ext <;> exact mul_zero _
  smul_add r a b := by ext <;> exact mul_add _ _ _
  add_smul r s a := by ext <;> exact add_mul _ _ _
  zero_smul a := by ext <;> exact zero_mul _

/-- Linear equivalence between `QuadField` and `Fin 12 → ℝ`. -/
def toFin : QuadField ≃ₗ[ℝ] (Fin 12 → ℝ) where
  toFun X := ![X.p00, X.p10, X.p01, X.p20, X.p11, X.p02,
    X.q00, X.q10, X.q01, X.q20, X.q11, X.q02]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11⟩
  left_inv X := by cases X; rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  map_add' X Y := by
    ext i
    fin_cases i <;> rfl
  map_smul' c X := by
    ext i
    fin_cases i <;> rfl


/-- Linear equivalence between `QuadField` and `EuclideanSpace ℝ (Fin 12)`. -/
def toEuclid : QuadField ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 12) :=
  toFin.trans (WithLp.linearEquiv 2 ℝ (Fin 12 → ℝ)).symm

instance : NormedAddCommGroup QuadField :=
  NormedAddCommGroup.induced QuadField (EuclideanSpace ℝ (Fin 12))
    toEuclid.toAddMonoidHom toEuclid.injective

instance : NormedSpace ℝ QuadField :=
  NormedSpace.induced ℝ QuadField (EuclideanSpace ℝ (Fin 12)) toEuclid.toLinearMap

instance : FiniteDimensional ℝ QuadField :=
  FiniteDimensional.of_injective toEuclid.toLinearMap toEuclid.injective

instance : CompleteSpace QuadField :=
  FiniteDimensional.completeSpace ℝ QuadField

/-- Evaluation of a quadratic vector field at `(x, y) : ℝ × ℝ`. -/
def eval (X : QuadField) (p : ℝ × ℝ) : ℝ × ℝ :=
  (X.p00 + X.p10 * p.1 + X.p01 * p.2 + X.p20 * p.1 ^ 2 + X.p11 * p.1 * p.2 + X.p02 * p.2 ^ 2,
   X.q00 + X.q10 * p.1 + X.q01 * p.2 + X.q20 * p.1 ^ 2 + X.q11 * p.1 * p.2 + X.q02 * p.2 ^ 2)


end QuadField
/-- `γ` is an integral curve of `X` on `s ⊆ ℝ`. -/
def IsIntegralCurveOn (X : QuadField) (γ : ℝ → ℝ × ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt γ (X.eval (γ t)) t

/-- `Γ` is a periodic orbit (non-equilibrium closed trajectory) of `X`. -/
def IsPeriodicOrbit (X : QuadField) (Γ : Set (ℝ × ℝ)) : Prop :=
  ∃ γ : ℝ → ℝ × ℝ, ∃ T > 0,
    (∀ t, HasDerivAt γ (X.eval (γ t)) t) ∧
    (∀ t, γ (t + T) = γ t) ∧
    Γ = Set.range γ ∧
    (∃ t, γ t ≠ γ 0)

/-- `T₀ > 0` is the minimal positive period of a parametrization `γ` of `Γ`. -/
def IsMinimalPeriodParam (X : QuadField) (Γ : Set (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ) (T₀ : ℝ) : Prop :=
  0 < T₀ ∧
  (∀ t, HasDerivAt γ (X.eval (γ t)) t) ∧
  (∀ t, γ (t + T₀) = γ t) ∧
  Γ = Set.range γ ∧
  (∃ t, γ t ≠ γ 0) ∧
  (∀ T > 0, (∀ t, γ (t + T) = γ t) → T₀ ≤ T)

/-- `Γ` is a limit cycle (an isolated periodic orbit) of `X`. -/
def IsLimitCycle (X : QuadField) (Γ : Set (ℝ × ℝ)) : Prop :=
  IsPeriodicOrbit X Γ ∧ ∃ W ∈ 𝓝ˢ Γ, ∀ Γ', IsPeriodicOrbit X Γ' → Γ' ⊆ W → Γ' = Γ

/-- `P` is a smooth first-return map for `Γ` on a transverse section `p₀ + s • n`. -/
def IsFirstReturnMap (X : QuadField) (Γ : Set (ℝ × ℝ)) (p₀ n : ℝ × ℝ) (T₀ : ℝ)
    (P τ : ℝ → ℝ) (δ : ℝ) : Prop :=
  p₀ ∈ Γ ∧
  (∃ γ, γ 0 = p₀ ∧ IsMinimalPeriodParam X Γ γ T₀) ∧
  det2 (X.eval p₀) n ≠ 0 ∧
  0 < δ ∧
  ContDiffOn ℝ (⊤ : ℕ∞) P (Set.Ioo (-δ) δ) ∧
  ContDiffOn ℝ (⊤ : ℕ∞) τ (Set.Ioo (-δ) δ) ∧
  P 0 = 0 ∧
  τ 0 = T₀ ∧
  ∀ s ∈ Set.Ioo (-δ) δ, ∃ γ : ℝ → ℝ × ℝ,
    (∀ t ∈ Set.Icc 0 (τ s), HasDerivAt γ (X.eval (γ t)) t) ∧
    γ 0 = p₀ + s • n ∧
    γ (τ s) = p₀ + P s • n ∧
    0 < τ s ∧
    ∀ t ∈ Set.Ioo 0 (τ s), γ t ∉ (fun u => p₀ + u • n) '' Set.Ioo (-δ) δ

/-- Order of the zero of `P(s) - s` at `s = 0` in `ℕ∞` (returning `⊤` if all derivatives vanish). -/
def returnMultiplicity (P : ℝ → ℝ) : ℕ∞ :=
  sInf { m : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = m ∧ iteratedDeriv n (fun s => P s - s) 0 ≠ 0 }

/-- Floquet multiplier `P'(0)` of a periodic orbit `Γ` (well-definedness independent of section
is proved in `Poincare.lean`). -/
def floquetMultiplier (X : QuadField) (Γ : Set (ℝ × ℝ)) : ℝ :=
  Classical.epsilon fun μ : ℝ =>
    ∃ p₀ n T₀ P τ δ, IsFirstReturnMap X Γ p₀ n T₀ P τ δ ∧ μ = deriv P 0

/-- Multiplicity of a limit cycle `Γ` as the order of the zero of `P(s) - s` at `0`. -/
def limitCycleMultiplicity (X : QuadField) (Γ : Set (ℝ × ℝ)) : ℕ∞ :=
  sInf { m : ℕ∞ | ∃ p₀ n T₀ P τ δ, IsFirstReturnMap X Γ p₀ n T₀ P τ δ ∧ m = returnMultiplicity P }

/-- Total number of limit cycles of `X` in `ℝ²`, counted with multiplicities. -/
def totalLimitCycleMultiplicity (X : QuadField) : ℕ∞ :=
  ⨆ (s : Finset (Set (ℝ × ℝ))) (_ : ∀ Γ ∈ s, IsLimitCycle X Γ),
    ∑ Γ ∈ s, limitCycleMultiplicity X Γ

/-- Hyperbolicity: Floquet multiplier `≠ 1`. -/
def IsHyperbolic (X : QuadField) (Γ : Set (ℝ × ℝ)) : Prop :=
  floquetMultiplier X Γ ≠ 1

/-- Attracting cycle: `0 < floquetMultiplier < 1`. -/
def IsAttracting (X : QuadField) (Γ : Set (ℝ × ℝ)) : Prop :=
  0 < floquetMultiplier X Γ ∧ floquetMultiplier X Γ < 1

/-- Repelling cycle: `1 < floquetMultiplier`. -/
def IsRepelling (X : QuadField) (Γ : Set (ℝ × ℝ)) : Prop :=
  1 < floquetMultiplier X Γ


/-- Total limit cycle multiplicity of `X` restricted to orbits satisfying `P`. -/
def cycleMultiplicityIn (X : QuadField) (P : Set (ℝ × ℝ) → Prop) : ℕ∞ :=
  ⨆ (s : Finset (Set (ℝ × ℝ))) (_ : ∀ Γ ∈ s, IsLimitCycle X Γ ∧ P Γ),
    ∑ Γ ∈ s, limitCycleMultiplicity X Γ

end I41
end
end
section
noncomputable section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace I41

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Construct a `Vec3` from three real coordinates. -/
def vec3 (x y z : ℝ) : Vec3 := WithLp.toLp 2 ![x, y, z]

@[simp] lemma vec3_0 (x y z : ℝ) : vec3 x y z 0 = x := rfl
@[simp] lemma vec3_1 (x y z : ℝ) : vec3 x y z 1 = y := rfl
@[simp] lemma vec3_2 (x y z : ℝ) : vec3 x y z 2 = z := rfl

lemma vec3_eq_iff (u : Vec3) (x y z : ℝ) :
    u = vec3 x y z ↔ u 0 = x ∧ u 1 = y ∧ u 2 = z := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    ext i
    fin_cases i <;> assumption

lemma norm_vec3_sq (x y z : ℝ) : ‖vec3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2, Real.norm_eq_abs, sq_abs]

lemma norm_vec3 (x y z : ℝ) : ‖vec3 x y z‖ = Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
  rw [← norm_vec3_sq, Real.sqrt_sq (norm_nonneg _)]

@[simp] lemma vec3_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3 x₁ y₁ z₁ - vec3 x₂ y₂ z₂ = vec3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  ext i
  fin_cases i <;> simp

lemma norm_vec3_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ‖vec3 x₁ y₁ z₁ - vec3 x₂ y₂ z₂‖ =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2) := by
  rw [vec3_sub, norm_vec3]

lemma vec3_norm_sq (u : Vec3) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

lemma inner_vec3 (u v : Vec3) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

@[fun_prop]
lemma continuous_vec3 {α : Type*} [TopologicalSpace α] {f g h : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun a => vec3 (f a) (g a) (h a)) := by
  unfold vec3
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> assumption

/-- Closed upper hemisphere `S²_+ ⊆ ℝ³` serving as the Poincaré disc. -/
structure PoincareDisc where
  val : Vec3
  norm_eq : ‖val‖ = 1
  third_nonneg : 0 ≤ val 2

namespace PoincareDisc

@[ext] theorem ext {x y : PoincareDisc} : x.val = y.val → x = y := by
  cases x
  cases y
  intro h
  cases h
  rfl

lemma val_ne_zero (u : PoincareDisc) : u.val ≠ 0 := by
  intro h
  have := u.norm_eq
  rw [h, norm_zero] at this
  norm_num at this

lemma val_injective : Function.Injective PoincareDisc.val := by
  intro u v h
  ext1
  exact h

/-- Great-circle distance in radians on `PoincareDisc`. -/
def greatCircleDist (u v : PoincareDisc) : ℝ :=
  InnerProductGeometry.angle u.val v.val

lemma greatCircleDist_eq_arccos (u v : PoincareDisc) :
    greatCircleDist u v = Real.arccos ⟪u.val, v.val⟫ := by
  simp [greatCircleDist, InnerProductGeometry.angle, u.norm_eq, v.norm_eq]

lemma greatCircleDist_self (u : PoincareDisc) : greatCircleDist u u = 0 :=
  InnerProductGeometry.angle_self u.val_ne_zero

lemma greatCircleDist_comm (u v : PoincareDisc) :
    greatCircleDist u v = greatCircleDist v u :=
  InnerProductGeometry.angle_comm u.val v.val

lemma greatCircleDist_nonneg (u v : PoincareDisc) : 0 ≤ greatCircleDist u v :=
  InnerProductGeometry.angle_nonneg u.val v.val

lemma greatCircleDist_le_pi (u v : PoincareDisc) : greatCircleDist u v ≤ Real.pi :=
  InnerProductGeometry.angle_le_pi u.val v.val

lemma greatCircleDist_eq_zero_iff (u v : PoincareDisc) :
    greatCircleDist u v = 0 ↔ u = v := by
  constructor
  · intro h
    obtain ⟨_, r, hr_pos, hr_eq⟩ := InnerProductGeometry.angle_eq_zero_iff.1 h
    have hn : ‖v.val‖ = r * ‖u.val‖ := by
      rw [hr_eq, norm_smul, Real.norm_of_nonneg hr_pos.le]
    rw [u.norm_eq, v.norm_eq, mul_one] at hn
    ext1
    rw [hr_eq, ← hn, one_smul]
  · rintro rfl
    exact greatCircleDist_self u

/-- Spherical triangle inequality for great-circle distance. -/
lemma greatCircleDist_triangle (u v w : PoincareDisc) :
    greatCircleDist u w ≤ greatCircleDist u v + greatCircleDist v w := by
  set a := greatCircleDist u v
  set b := greatCircleDist v w
  set c := greatCircleDist u w
  have ha0 : 0 ≤ a := greatCircleDist_nonneg u v
  have hb0 : 0 ≤ b := greatCircleDist_nonneg v w
  have hc0 : 0 ≤ c := greatCircleDist_nonneg u w
  have hcpi : c ≤ Real.pi := greatCircleDist_le_pi u w
  rcases le_total Real.pi (a + b) with hpi | hlt
  · exact hcpi.trans hpi
  · rw [← Real.strictAntiOn_cos.le_iff_ge (Set.mem_Icc.2 ⟨add_nonneg ha0 hb0, hlt⟩)
      (Set.mem_Icc.2 ⟨hc0, hcpi⟩)]
    rw [Real.cos_add]
    have hca : Real.cos a = ⟪u.val, v.val⟫ := by
      simpa [a, greatCircleDist, u.norm_eq, v.norm_eq] using
        InnerProductGeometry.cos_angle u.val v.val
    have hcb : Real.cos b = ⟪v.val, w.val⟫ := by
      simpa [b, greatCircleDist, v.norm_eq, w.norm_eq] using
        InnerProductGeometry.cos_angle v.val w.val
    have hcc : Real.cos c = ⟪u.val, w.val⟫ := by
      simpa [c, greatCircleDist, u.norm_eq, w.norm_eq] using
        InnerProductGeometry.cos_angle u.val w.val
    have hsa : 0 ≤ Real.sin a := InnerProductGeometry.sin_angle_nonneg u.val v.val
    have hsb : 0 ≤ Real.sin b := InnerProductGeometry.sin_angle_nonneg v.val w.val
    set u_perp := u.val - ⟪u.val, v.val⟫ • v.val
    set w_perp := w.val - ⟪w.val, v.val⟫ • v.val
    have huv : ⟪u.val, v.val⟫ = Real.cos a := hca.symm
    have hvu : ⟪v.val, u.val⟫ = Real.cos a := (real_inner_comm _ _).trans hca.symm
    have hvw : ⟪v.val, w.val⟫ = Real.cos b := hcb.symm
    have hwv : ⟪w.val, v.val⟫ = Real.cos b := (real_inner_comm _ _).trans hcb.symm
    have huw : ⟪u.val, w.val⟫ = Real.cos c := hcc.symm
    have hu_sq : ‖u_perp‖ ^ 2 = Real.sin a ^ 2 := by
      have hvv : ⟪v.val, v.val⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, v.norm_eq, one_pow]
      have huu : ⟪u.val, u.val⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, u.norm_eq, one_pow]
      rw [← real_inner_self_eq_norm_sq]
      simp only [u_perp, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, hvv, huu, huv, hvu]
      nlinarith [Real.sin_sq_add_cos_sq a]
    have hw_sq : ‖w_perp‖ ^ 2 = Real.sin b ^ 2 := by
      have hvv : ⟪v.val, v.val⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, v.norm_eq, one_pow]
      have hww : ⟪w.val, w.val⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, w.norm_eq, one_pow]
      rw [← real_inner_self_eq_norm_sq]
      simp only [w_perp, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, hvv, hww, hvw, hwv]
      nlinarith [Real.sin_sq_add_cos_sq b]
    have hu_norm : ‖u_perp‖ = Real.sin a := by
      have h1 := congrArg Real.sqrt hu_sq
      simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hsa] using h1
    have hw_norm : ‖w_perp‖ = Real.sin b := by
      have h1 := congrArg Real.sqrt hw_sq
      simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hsb] using h1
    have hcs : |⟪u_perp, w_perp⟫| ≤ Real.sin a * Real.sin b := by
      rw [← hu_norm, ← hw_norm]
      exact abs_real_inner_le_norm u_perp w_perp
    have hinner : ⟪u_perp, w_perp⟫ = Real.cos c - Real.cos a * Real.cos b := by
      have hvv : ⟪v.val, v.val⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, v.norm_eq, one_pow]
      simp only [u_perp, w_perp, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, hvv, huv, hvw, hwv, huw]
      ring
    rw [hinner] at hcs
    linarith [(abs_le.1 hcs).1]

/-- Chord-length identity `‖u.val - v.val‖ = 2 * sin (greatCircleDist u v / 2)`. -/
lemma norm_sub_eq_two_sin_half (u v : PoincareDisc) :
    ‖u.val - v.val‖ = 2 * Real.sin (greatCircleDist u v / 2) := by
  set θ := greatCircleDist u v
  have hθ0 : 0 ≤ θ := greatCircleDist_nonneg u v
  have hθpi : θ ≤ Real.pi := greatCircleDist_le_pi u v
  have hsin_nn : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hcos : Real.cos θ = ⟪u.val, v.val⟫ := by
    simpa [θ, greatCircleDist, u.norm_eq, v.norm_eq] using
      InnerProductGeometry.cos_angle u.val v.val
  have hsq : ‖u.val - v.val‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    have huu : ⟪u.val, u.val⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, u.norm_eq, one_pow]
    have hvv : ⟪v.val, v.val⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, v.norm_eq, one_pow]
    have huv : ⟪u.val, v.val⟫ = Real.cos θ := hcos.symm
    have hvu : ⟪v.val, u.val⟫ = Real.cos θ := (real_inner_comm _ _).trans hcos.symm
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, huu, hvv, huv, hvu]
    have hcos_double : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      rw [mul_div_cancel₀ _ (by norm_num)] at h
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    linarith
  have h1 := congrArg Real.sqrt hsq
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sin (θ / 2))] using h1

/-- Chord length is bounded above by great-circle distance. -/
lemma norm_sub_le_greatCircleDist (u v : PoincareDisc) :
    ‖u.val - v.val‖ ≤ greatCircleDist u v := by
  rw [norm_sub_eq_two_sin_half]
  set θ := greatCircleDist u v
  rcases eq_or_lt_of_le (greatCircleDist_nonneg u v) with h0 | hpos
  · have hθ0 : θ = 0 := h0.symm
    rw [hθ0]; simp
  · have hsin := Real.sin_lt (half_pos hpos)
    linarith

/-- Great-circle distance is at most `π / 2` times chord length. -/
lemma greatCircleDist_le_pi_div_two_mul_norm_sub (u v : PoincareDisc) :
    greatCircleDist u v ≤ (Real.pi / 2) * ‖u.val - v.val‖ := by
  rw [norm_sub_eq_two_sin_half]
  set θ := greatCircleDist u v
  have hθ0 : 0 ≤ θ := greatCircleDist_nonneg u v
  have hθpi : θ ≤ Real.pi := greatCircleDist_le_pi u v
  have hsin := Real.mul_le_sin (by linarith) (by linarith : θ / 2 ≤ Real.pi / 2)
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2 : (2 / Real.pi) * θ ≤ 2 * Real.sin (θ / 2) := by linarith
  calc θ = (Real.pi / 2) * ((2 / Real.pi) * θ) := by field_simp [hpi.ne']
    _ ≤ (Real.pi / 2) * (2 * Real.sin (θ / 2)) := mul_le_mul_of_nonneg_left h2 (by positivity)

instance : MetricSpace PoincareDisc where
  dist := greatCircleDist
  dist_self := greatCircleDist_self
  dist_comm := greatCircleDist_comm
  dist_triangle := greatCircleDist_triangle
  eq_of_dist_eq_zero := fun h => (greatCircleDist_eq_zero_iff _ _).1 h

lemma dist_eq (u v : PoincareDisc) : dist u v = greatCircleDist u v := rfl

lemma dist_eq_arccos (u v : PoincareDisc) : dist u v = Real.arccos ⟪u.val, v.val⟫ :=
  greatCircleDist_eq_arccos u v

lemma norm_sub_le_dist (u v : PoincareDisc) : ‖u.val - v.val‖ ≤ dist u v :=
  norm_sub_le_greatCircleDist u v

lemma dist_le_pi_div_two_mul_norm_sub (u v : PoincareDisc) :
    dist u v ≤ (Real.pi / 2) * ‖u.val - v.val‖ :=
  greatCircleDist_le_pi_div_two_mul_norm_sub u v

lemma continuous_val : Continuous PoincareDisc.val := by
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε, hε, fun v hv => ?_⟩
  exact (norm_sub_le_dist v u).trans_lt (by simpa [dist_eq_norm] using hv)

/-- Subtype of the unit upper hemisphere in `Vec3` with the Euclidean subspace topology. -/
abbrev SphereSub := { u : Vec3 // ‖u‖ = 1 ∧ 0 ≤ u 2 }

/-- Homeomorphism between `PoincareDisc` (great-circle metric) and the Euclidean subspace `S²_+`. -/
def toSphereSubHomeomorph : PoincareDisc ≃ₜ SphereSub where
  toFun u := ⟨u.val, u.norm_eq, u.third_nonneg⟩
  invFun u := ⟨u.1, u.2.1, u.2.2⟩
  left_inv u := by cases u; rfl
  right_inv u := by cases u; rfl
  continuous_toFun := continuous_val.subtype_mk _
  continuous_invFun := by
    rw [Metric.continuous_iff]
    intro u ε hε
    refine ⟨ε / (Real.pi / 2), div_pos hε (by positivity), fun v hv => ?_⟩
    have h1 : dist (⟨v.1, v.2.1, v.2.2⟩ : PoincareDisc) ⟨u.1, u.2.1, u.2.2⟩ ≤
        (Real.pi / 2) * ‖v.1 - u.1‖ := dist_le_pi_div_two_mul_norm_sub _ _
    have h2 : ‖v.1 - u.1‖ < ε / (Real.pi / 2) := by
      simpa [Subtype.dist_eq, dist_eq_norm] using hv
    calc dist (⟨v.1, v.2.1, v.2.2⟩ : PoincareDisc) ⟨u.1, u.2.1, u.2.2⟩
        ≤ (Real.pi / 2) * ‖v.1 - u.1‖ := h1
      _ < (Real.pi / 2) * (ε / (Real.pi / 2)) :=
          mul_lt_mul_of_pos_left h2 (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)

instance : CompactSpace PoincareDisc := by
  let S : Set Vec3 := { u : Vec3 | ‖u‖ = 1 ∧ 0 ≤ u 2 }
  have hS_closed : IsClosed S :=
    (isClosed_eq continuous_norm continuous_const).inter
      (isClosed_le continuous_const ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)))
  have hS_bounded : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Vec3)]
    refine ⟨1, fun u hu => ?_⟩
    simpa [mem_closedBall_zero_iff] using hu.1.le
  have hS_compact : IsCompact S :=
    Metric.isCompact_of_isClosed_isBounded hS_closed hS_bounded
  have : CompactSpace SphereSub := isCompact_iff_compactSpace.1 hS_compact
  exact toSphereSubHomeomorph.symm.compactSpace

end PoincareDisc

/-- Poincaré embedding `(x, y) ↦ (x, y, 1) / √(1 + x² + y²)`. -/
def poincareEmbed (z : ℝ × ℝ) : PoincareDisc :=
  let r := Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2)
  { val := vec3 (z.1 / r) (z.2 / r) (1 / r)
    norm_eq := by
      have hr : r ^ 2 = 1 + z.1 ^ 2 + z.2 ^ 2 := Real.sq_sqrt (by positivity)
      have hr0 : r ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
      rw [norm_vec3]
      rw [show (z.1 / r) ^ 2 + (z.2 / r) ^ 2 + (1 / r) ^ 2 = 1 by
        field_simp [hr0]; nlinarith]
      exact Real.sqrt_one
    third_nonneg := by
      change 0 ≤ 1 / Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2)
      positivity }

/-- North pole `N = (0, 1, 0)` on the Poincaré equator. -/
def northPole : PoincareDisc where
  val := vec3 0 1 0
  norm_eq := by rw [norm_vec3]; norm_num
  third_nonneg := by simp


end I41
end
end
section
noncomputable section
open Set Metric Filter Topology
namespace I41
abbrev Plane := ℝ × ℝ
abbrev Orbit := Set Plane

def lam : ℝ := 1 / Real.sqrt 3

def base : QuadField :=
  ⟨0, lam, -1, 1, 0, 0, 0, 1, lam, 2 * lam, 1, 0⟩

def parabola (x : ℝ) : ℝ := x ^ 2 / 2 - lam * x - (1 + lam ^ 2) / 2

def arc (x : ℝ) : PoincareDisc := poincareEmbed (x, parabola x)

def saddle : PoincareDisc := poincareEmbed (-2 * lam, 2 / 3)

def q : PoincareDisc := northPole

/-- The two branches are marked separately. Their time orientations are
from q to the saddle and from the saddle to q respectively. -/
def incoming : Set PoincareDisc := closure (arc '' Iio (-2 * lam))
def outgoing : Set PoincareDisc := closure (arc '' Ioi (-2 * lam))
def graphic : Set PoincareDisc := incoming ∪ outgoing

/-- The metric on the hemisphere is the round great-circle metric. -/
def distanceToGraphic (Γ : Orbit) : ℝ :=
  hausdorffDist (poincareEmbed '' Γ) graphic

def counted (F : QuadField) (δ : ℝ) : Set Orbit :=
  {Γ | IsLimitCycle F Γ ∧ distanceToGraphic Γ < δ}

def n (F : QuadField) (δ : ℝ) : ℕ∞ := (counted F δ).encard

def multiplicityCount (F : QuadField) (δ : ℝ) : ℕ∞ :=
  cycleMultiplicityIn F (fun Γ => distanceToGraphic Γ < δ)

def cyclicity : ℕ∞ :=
  ⨅ (V : Set QuadField) (_ : IsOpen V) (_ : base ∈ V) (δ : ℝ) (_ : 0 < δ),
    ⨆ (F : QuadField) (_ : F ∈ V), n F δ

def Upper : Prop :=
  ∃ V : Set QuadField, IsOpen V ∧ base ∈ V ∧ ∃ δ > 0, ∀ F ∈ V, n F δ ≤ 3

def UpperWithMultiplicity : Prop :=
  ∃ V : Set QuadField, IsOpen V ∧ base ∈ V ∧ ∃ δ > 0, ∀ F ∈ V, multiplicityCount F δ ≤ 3

def Sharp : Prop :=
  ∀ U ∈ 𝓝 base, ∀ δ > 0, ∃ F ∈ U, ∃ Γ : Fin 3 → Orbit,
    Function.Injective Γ ∧ ∀ i, IsPeriodicOrbit F (Γ i) ∧
      IsHyperbolic F (Γ i) ∧ distanceToGraphic (Γ i) < δ

/-- Main target, with no inputs. This is a proposition, not a proof. -/
def Theorem11 : Prop := Upper ∧ Sharp ∧ cyclicity = 3

def multiplicityCyclicity : ℕ∞ :=
  ⨅ (V : Set QuadField) (_ : IsOpen V) (_ : base ∈ V) (δ : ℝ) (_ : 0 < δ),
    ⨆ (F : QuadField) (_ : F ∈ V), multiplicityCount F δ


end I41
end
end

@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace I41
theorem Palomar.theorem_1_1 :
    (∃ V : Set QuadField, IsOpen V ∧ base ∈ V ∧ ∃ δ₀ > 0, ∀ F ∈ V, ∀ δ ∈ Ioc 0 δ₀,
      n F δ ≤ 3 ∧ multiplicityCount F δ ≤ 3 ∧
      (n F δ = 3 → ∀ Γ ∈ counted F δ, IsHyperbolic F Γ)) ∧
    (∀ U ∈ 𝓝 base, ∀ δ > 0, ∃ F ∈ U, ∃ Γ : Fin 3 → Orbit,
      Injective Γ ∧ IsAttracting F (Γ 0) ∧ IsRepelling F (Γ 1) ∧ IsAttracting F (Γ 2) ∧
      ∀ i, IsPeriodicOrbit F (Γ i) ∧ IsHyperbolic F (Γ i) ∧ distanceToGraphic (Γ i) < δ) ∧
    cyclicity = 3 ∧ multiplicityCyclicity = 3 := by sorry
end I41
