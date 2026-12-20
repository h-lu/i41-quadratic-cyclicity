module

public import I41.Lower.Height

@[expose] public section

/-! Exact equations in the infinity chart and the correction of the divergence
by the logarithmic derivative of a positive coordinate. -/
noncomputable section
open Set Filter Topology Real
namespace I41.Lower.Plan

variable (d : Plan)

def z (p : Plane) := 1 / (p.2+d.B)
def corrected (ρ : ℝ) (p : Plane) :=
  (d.field ρ).div p - 3*d.z p*((d.field ρ).eval p).2

def innerPoint (ρ x w : ℝ) : Plane := (x/(ρ*w),1/(ρ^2*w)-d.B)
def U (ρ w : ℝ) := 1-d.B*ρ^2*w
def j (ρ : ℝ) := (d.c-1)/2-d.g*ρ+ρ^2*d.d₁
def J (ρ x w : ℝ) := 2*d.g*x+(1+ρ^2*d.d₂)*x^2+ρ*d.j ρ*x*w
def R (ρ x w : ℝ) := x+ρ*d.J ρ x w
def L (ρ x w : ℝ) :=
  d.U ρ w - ρ*x + ρ^2*d.j ρ*x^2 + d.a*d.B*ρ^3*x + d.b*d.B*ρ^3*(d.U ρ w+1)
def driftP (ρ x : ℝ) := d.P x + ρ^2*d.d₂*x^3
def D (ρ x w : ℝ) := ρ*d.driftP ρ x + d.L ρ x w*w
def E (ρ x w : ℝ) := 3*d.J ρ x w-4*d.g*x-w-d.a*d.U ρ w
def innerClock (ρ x w : ℝ) := -ρ*w / d.D ρ x w
def innerCost (ρ x w : ℝ) := ρ*d.E ρ x w / d.D ρ x w
def eta (k ρ x y : ℝ) := d.guard k x * height ρ y

lemma inner_z (ρ x w : ℝ) : d.z (d.innerPoint ρ x w) = ρ^2*w := by
  simp [z,innerPoint]

lemma inner_domain {ρ w : ℝ} (hρ : 0 < ρ) (hw : 0 < w) (x : ℝ) :
    0 < (d.innerPoint ρ x w).2+d.B := by
  simp only [innerPoint,sub_add_cancel]
  positivity

lemma E_zero (x w : ℝ) : d.E 0 x w = d.P' x - w := by
  unfold E J U P'
  ring

lemma D_zero (x w : ℝ) : d.D 0 x w = w := by simp [D,L,U]

lemma inner_eval_snd {ρ w : ℝ} (hρ : 0 < ρ) (hw : 0 < w) (x : ℝ) :
    ρ^3*w^2*((d.field ρ).eval (d.innerPoint ρ x w)).2 = d.R ρ x w := by
  rw [innerPoint,field_eval]
  dsimp only [R,J,j,B]
  field_simp
  ring

lemma inner_eval_fst {ρ w : ℝ} (hρ : 0 < ρ) (hw : 0 < w) (x : ℝ) :
    ρ^2*w^2*((d.field ρ).eval (d.innerPoint ρ x w)).1 = x*d.R ρ x w - d.D ρ x w := by
  rw [innerPoint,field_eval,D,driftP,P_eq]
  dsimp only [R,J,L,j,U]
  field_simp
  ring

lemma inner_eval {ρ w x : ℝ} (hρ : 0 < ρ) (hw : 0 < w) (hD : 0 < d.D ρ x w) :
    d.innerClock ρ x w • (d.field ρ).eval (d.innerPoint ρ x w) =
      ((1-x*d.R ρ x w / d.D ρ x w)/(ρ*w),-d.R ρ x w / (ρ^2*w*d.D ρ x w)) := by
  apply Prod.ext
  · simp only [Prod.smul_fst,smul_eq_mul,innerClock]
    field_simp
    linarith [d.inner_eval_fst hρ hw x]
  · simp only [Prod.smul_snd,smul_eq_mul,innerClock]
    field_simp
    linarith [d.inner_eval_snd hρ hw x]

lemma inner_corrected {ρ w x : ℝ} (hρ : 0 < ρ) (hw : 0 < w) (hD : 0 < d.D ρ x w) :
    d.innerClock ρ x w * d.corrected ρ (d.innerPoint ρ x w) = d.innerCost ρ x w := by
  rw [corrected,inner_z,innerClock,innerCost]
  have hdv : (d.field ρ).div (d.innerPoint ρ x w) =
      1+(3+4*d.g*ρ)*(x/(ρ*w))+d.a*ρ^2*(1/(ρ^2*w)-d.B) := d.divergence _ _ _
  rw [hdv]
  have hy := d.inner_eval_snd hρ hw x
  unfold R at hy
  unfold E U
  field_simp
  linarith

lemma eta_pos {ρ k : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (x y : ℝ) : 0 < d.eta k ρ x y :=
  mul_pos (d.guard_pos hk _) (height_spec hρ _).1

def innerRhs (k ρ x y : ℝ) :=
  (height ρ y + ρ) * (d.R ρ x (d.eta k ρ x y) / d.D ρ x (d.eta k ρ x y) -
    d.guard' k x / d.guard k x)

def innerLimit (k x y : ℝ) := (x-d.guard' k x * max y 0) / d.guard k x

lemma eta_rate {ρ k x y : ℝ} (hk : 0 < k) (hρ : 0 < ρ) :
    d.guard' k x * height ρ y + d.guard k x *
      (height ρ y/(height ρ y + ρ) * d.innerRhs k ρ x y) =
      d.eta k ρ x y * (d.R ρ x (d.eta k ρ x y) / d.D ρ x (d.eta k ρ x y)) := by
  have hp := (height_spec hρ y).1
  have hg := d.guard_pos hk x
  unfold innerRhs
  rw [← mul_assoc (height ρ y / _) (height ρ y + ρ),div_mul_cancel₀ _ (add_pos hp hρ).ne']
  unfold eta
  generalize d.R ρ x (d.guard k x * height ρ y) / d.D ρ x (d.guard k x * height ρ y) = A
  field_simp
  ring

end I41.Lower.Plan
