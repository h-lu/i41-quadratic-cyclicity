module

public import I41.Lower.Line
public import I41.Lower.Physical

@[expose] public section

/-!
Exact outer coordinates. The auxiliary argument v stands for ρ X.
It is kept separate so the coefficient functions have regular limits
at the ends of the compactified line.
-/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Lower

namespace Line

def K (ρ v : ℝ) := ρ^2+v^2
def rad (ρ v y : ℝ) := 1-2*K ρ v*y
def Q (ρ v y : ℝ) := 1+√(rad ρ v y)
def Z (ρ t v y : ℝ) := A t * Q ρ v y

lemma Q_pos (ρ v y : ℝ) : 0 < Q ρ v y := by unfold Q; positivity
lemma Q_gt {ρ v y : ℝ} (hr : 0 < rad ρ v y) : 1 < Q ρ v y :=
  lt_add_of_pos_right _ (Real.sqrt_pos.mpr hr)
lemma Z_pos {t : ℝ} (ht : t ∈ openI) (ρ v y : ℝ) : 0 < Z ρ t v y :=
  mul_pos (A_pos ht) (Q_pos _ _ _)

lemma Q_sq {ρ v y : ℝ} (hr : 0 < rad ρ v y) :
    (Q ρ v y)^2 - 2*Q ρ v y = -2*K ρ v*y := by
  have h := sq_sqrt hr.le
  unfold Q
  rw [show (1+√(rad ρ v y))^2 - 2*(1+√(rad ρ v y)) = (√(rad ρ v y))^2-1 by ring,h,rad]
  ring

lemma K_actual {t : ℝ} (ht : t ∈ openI) (ρ : ℝ) : K ρ (ρ*X t) * A t = ρ^2 := by
  rw [A_eq ht,K]
  field_simp

end Line

namespace Plan
open Line

def Yz (d : Plan) (ρ t v y : ℝ) := 1-d.B*Z ρ t v y

def G (d : Plan) (ρ t v y : ℝ) :=
  Line.B t * Q ρ v y - d.Yz ρ t v y + (1+d.g*ρ)*C t * Q ρ v y +
    d.a*ρ*v*d.Yz ρ t v y + d.b*ρ*K ρ v * (d.Yz ρ t v y)^2 / Q ρ v y

def M (d : Plan) (ρ t v y : ℝ) :=
  -d.g*v - Q ρ v y * ((1+ρ^2*d.d₂)*C t+d.j ρ*Line.B t)

def V (d : Plan) (ρ t v y : ℝ) :=
  2*d.M ρ t v y*y + (Q ρ v y)^2*Line.A t*(d.d₁*Line.B t+d.d₂*C t) -
    d.a*C t*Q ρ v y*d.Yz ρ t v y - d.b*v*(d.Yz ρ t v y)^2

def correction (d : Plan) (ρ t v y : ℝ) :=
  1+d.g*v+d.a*K ρ v*d.Yz ρ t v y / Q ρ v y + 3*d.M ρ t v y

def pace (d : Plan) (ρ t v y : ℝ) := w t * Q ρ v y / d.G ρ t v y
def drive (d : Plan) (ρ t v y : ℝ) := d.pace ρ t v y * d.V ρ t v y
def toll (d : Plan) (ρ t v y : ℝ) := d.pace ρ t v y * d.correction ρ t v y

def outerPoint (d : Plan) (ρ t y : ℝ) : Plane :=
  (X t, 1 / Z ρ t (ρ*X t) y - d.B)
def W (d : Plan) (ρ : ℝ) (p : Plane) := d.psi p.1 p.2 * (d.z p)^2 / ρ^2

variable (d : Plan) {ρ t y : ℝ}

lemma outer_z (ρ t y : ℝ) : d.z (d.outerPoint ρ t y) = Z ρ t (ρ*X t) y := by
  simp [z,outerPoint]
lemma outer_mem (ht : t ∈ openI) (ρ y : ℝ) : d.outerPoint ρ t y ∈ d.region := by
  change 0 < 1/Z ρ t (ρ*X t) y - d.B + d.B
  rw [sub_add_cancel]
  exact one_div_pos.mpr (Z_pos ht _ _ _)

lemma psi_relation (x y : ℝ) : d.psi x y = y+d.B-(1+x^2)/2 := by
  unfold psi B
  ring

lemma outer_branch (ht : t ∈ openI) (ρ y : ℝ) :
    (1+(X t)^2)*Z ρ t (ρ*X t) y = Q ρ (ρ*X t) y := by
  rw [Z,A_eq ht]
  field_simp

lemma outer_W (ht : t ∈ openI) (hρ : 0 < ρ) (hr : 0 < rad ρ (ρ*X t) y) :
    d.W ρ (d.outerPoint ρ t y) = y := by
  rw [W,outer_z,psi_relation]
  simp only [outerPoint,sub_add_cancel]
  have hp := Z_pos ht ρ (ρ*X t) y
  have hQ := Q_sq hr
  have hK := K_actual ht ρ
  have hb := outer_branch ht ρ y
  rw [div_eq_iff (sq_pos_of_pos hρ).ne']
  calc
    _ = Z ρ t (ρ*X t) y * (1 - Q ρ (ρ*X t) y / 2) := by
      rw [← hb]
      field_simp
    _ = y * ρ^2 := by
      unfold Z
      rw [← hK]
      linear_combination -Line.A t / 2 * hQ

lemma outer_jacobian (ht : t ∈ openI) (hr : 0 < rad ρ (ρ*X t) y) :
    1-2*d.psi (X t) (d.outerPoint ρ t y).2*d.z (d.outerPoint ρ t y) ≠ 0 := by
  rw [outer_z,psi_relation]
  simp only [outerPoint,sub_add_cancel]
  have hp := Z_pos ht ρ (ρ*X t) y
  have hb := outer_branch ht ρ y
  have hQ := Q_gt hr
  have he : 1-2*(1/Z ρ t (ρ*X t) y-(1+X t^2)/2)*Z ρ t (ρ*X t) y = Q ρ (ρ*X t) y-1 := by
    rw [← hb]
    field_simp
    ring
  rw [he]
  exact (sub_pos.mpr hQ).ne'

lemma outer_eval (ht : t ∈ openI) (ρ y : ℝ) :
    d.z (d.outerPoint ρ t y) * ((d.field ρ).eval (d.outerPoint ρ t y)).1 =
      d.G ρ t (ρ*X t) y := by
  rw [outer_z,outerPoint,field_eval,G,B_eq ht,C_eq ht]
  have hA := A_pos ht
  have hQ := Q_pos ρ (ρ*X t) y
  have hK := K_actual ht ρ
  dsimp only [Yz,Z]
  have he := (eq_div_iff hA.ne').mpr hK
  rw [he]
  field_simp

lemma outer_M (ht : t ∈ openI) (ρ y : ℝ) :
    (1+d.g*ρ)*X t - d.z (d.outerPoint ρ t y)*((d.field ρ).eval (d.outerPoint ρ t y)).2 =
      d.M ρ t (ρ*X t) y := by
  rw [outer_z,outerPoint,field_eval,M,B_eq ht,C_eq ht]
  have hA := A_pos ht
  have hQ := Q_pos ρ (ρ*X t) y
  dsimp only [Z,j,B]
  field_simp
  ring

lemma outer_forcing (ht : t ∈ openI) (ρ y : ℝ) :
    (d.z (d.outerPoint ρ t y))^2 * d.forcing ρ (X t) (d.outerPoint ρ t y).2 =
      (Q ρ (ρ*X t) y)^2*Line.A t*(d.d₁*Line.B t+d.d₂*C t) -
        d.a*C t*Q ρ (ρ*X t) y*d.Yz ρ t (ρ*X t) y -
        d.b*(ρ*X t)*(d.Yz ρ t (ρ*X t) y)^2 := by
  rw [outer_z,outerPoint,forcing,B_eq ht,C_eq ht]
  have hA := A_pos ht
  have hQ := Q_pos ρ (ρ*X t) y
  dsimp only [Yz,Z]
  field_simp

lemma outer_corrected (ht : t ∈ openI) (ρ y : ℝ) :
    d.corrected ρ (d.outerPoint ρ t y) = d.correction ρ t (ρ*X t) y := by
  rw [corrected,correction,← d.outer_M ht,outerPoint,divergence]
  have hA := A_pos ht
  have hQ := Q_pos ρ (ρ*X t) y
  have hK := K_actual ht ρ
  have he := (eq_div_iff hA.ne').mpr hK
  dsimp only [Yz,Z]
  rw [he]
  field_simp
  ring

end Plan
end I41.Lower
