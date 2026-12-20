module

public import I41.Reduction.Linearization
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

/-! Section 2, the determinant in the stated order of the affine,
time and parameter columns. An integer triangularization certificate
keeps the algebra small. -/
noncomputable section
open Set Filter Topology Matrix
namespace I41.Reduction

abbrev ZMatrix := Matrix (Fin 12) (Fin 12) ℤ

def jac : ZMatrix := Matrix.of ![
  ![ 1, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
  ![ 2,  0,  0, -1, -1,  0,  1,  1,  0,  0,  0,  0],
  ![ 0,  0,  1,  1,  0, -1, -1,  0,  0,  0,  0,  0],
  ![ 0,  0,  1, -1,  0,  0,  1,  0,  0,  0,  0,  0],
  ![ 0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  1,  1],
  ![ 0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0],
  ![ 1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
  ![ 2,  1,  1,  0, -1, -1,  1,  0,  1,  0,  0,  0],
  ![ 1,  0,  0,  1,  1,  0,  0,  0,  0,  0,  0,  0],
  ![ 0,  0,  2,  0,  0, -1,  1,  0,  0,  0,  0,  0],
  ![ 0,  0,  1,  2,  0,  0,  1,  0,  0,  0,  0,  0],
  ![ 0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  1]]

def prep : ZMatrix := Matrix.of ![
  ![ 1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
  ![ 0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
  ![ 0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0],
  ![ 0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0],
  ![ 0,  0,  0,  0,  1,  0,  1,  0,  0,  0,  0,  0],
  ![ 0,  0,  0,  0,  0,  1,  1,  0,  0,  0,  0,  0],
  ![ 0,  0,  0,  0,  0,  0,  1,  1,  0,  0,  0,  0],
  ![ 0,  0,  0,  0,  0,  0,  0,  1,  1,  0,  0,  0],
  ![ 0,  0,  0,  0,  0,  0,  0,  0,  1,  1,  0,  0],
  ![ 0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0],
  ![ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0],
  ![ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1]]

def elim : ZMatrix := Matrix.of ![
  ![ 1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
  ![-2,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
  ![ 0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0],
  ![ 0,  0, -1,  1,  0,  0,  0,  0,  0,  0,  0,  0],
  ![ 0, -2, -3,  3,  4,  0,  0,  0,  0,  0,  0,  0],
  ![ 0,  0,  1, -1, -2,  2,  0,  0,  0,  0,  0,  0],
  ![ 1, -1, -1,  0,  0, -2,  1,  0,  0,  0,  0,  0],
  ![-1,  2,  1,  0,  0,  0, -2,  1,  0,  0,  0,  0],
  ![-1,  0, -1, -2,  0,  2,  2, -3,  2,  0,  0,  0],
  ![ 0,  0,  0,  0,  0,  1, -1,  1, -1,  1,  0,  0],
  ![ 0,  0,  0, -1, -3,  0,  3, -3,  3, -3,  1,  0],
  ![ 0,  0,  0,  1,  0,  0,  0,  0,  0,  0, -1,  3]]

def tri : ZMatrix := Matrix.of ![
  ![ 1, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
  ![ 0,  2,  0, -1, -1,  0,  1,  1,  0,  0,  0,  0],
  ![ 0,  0,  1,  1,  0, -1, -1,  0,  0,  0,  0,  0],
  ![ 0,  0,  0, -2,  0,  1,  2,  0,  0,  0,  0,  0],
  ![ 0,  0,  0,  0,  2,  3,  4, -2,  0,  0,  4,  4],
  ![ 0,  0,  0,  0,  0, -1, -2,  0,  0,  2, -2, -2],
  ![ 0,  0,  0,  0,  0,  0,  1, -1,  1, -2,  0,  0],
  ![ 0,  0,  0,  0,  0,  0,  0,  2, -1,  0,  0,  0],
  ![ 0,  0,  0,  0,  0,  0,  0,  0, -1,  2,  0,  0],
  ![ 0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0],
  ![ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -3, -3],
  ![ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  3]]


set_option maxHeartbeats 1500000 in
lemma factorization : elim * (prep * jac) = tri := by
  decide +kernel

lemma prep_det : prep.det = 1 := by
  have h : prep.IsUpperTriangular := by
    have h' : ∀ i j : Fin 12, j < i → prep i j = 0 := by
      intro i
      fin_cases i <;> decide +kernel
    intro i j
    exact h' i j
  rw [det_of_isUpperTriangular h]
  decide +kernel

lemma elim_det : elim.det = 48 := by
  have h : elim.IsLowerTriangular := by
    have h' : ∀ i j : Fin 12, i < j → elim i j = 0 := by
      intro i
      fin_cases i <;> decide +kernel
    intro i j
    exact h' i j
  rw [det_of_isLowerTriangular _ h]
  decide +kernel

lemma tri_det : tri.det = 144 := by
  have h : tri.IsUpperTriangular := by
    have h' : ∀ i j : Fin 12, j < i → tri i j = 0 := by
      intro i
      fin_cases i <;> decide +kernel
    intro i j
    exact h' i j
  rw [det_of_isUpperTriangular h]
  decide +kernel

lemma integer_det : jac.det = 3 := by
  have hh := congrArg Matrix.det factorization
  rw [det_mul,det_mul,tri_det,elim_det,prep_det] at hh
  linarith only [hh]

def jacobian := (Int.castRingHom ℝ).mapMatrix jac

theorem determinant : jacobian.det = 3 := by
  rw [jacobian,← RingHom.map_det,integer_det]
  norm_num

abbrev Directions := Fin 12 → ℝ

/-- Translation, (X,0), (Y,0), (0,X), (0,Y), speed,
and the five parameters in equation (2.2). -/
def paper (u : Directions) : Data :=
  ![(u 0,u 1),(u 2,u 4),(u 3,u 5),(u 6,u 7),(u 8,u 9),(u 10,u 11)]

lemma paper_smul (t : ℝ) (u : Directions) : paper (t • u) = t • paper u := by
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 1000000 in
lemma column_coefficients (u : Directions) (p : Plane) :
    column (paper u) p = (QuadField.toFin.symm (jacobian *ᵥ u)).eval p := by
  apply Prod.ext <;> norm_num [jacobian,jac,mulVec,dotProduct,Fin.sum_univ_succ,
    QuadField.toFin,QuadField.eval,column,variation,shift,changeL,origin,
    Circuit.field,Circuit.center,paper] <;> ring

end I41.Reduction
