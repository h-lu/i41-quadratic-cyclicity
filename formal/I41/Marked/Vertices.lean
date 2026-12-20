module

public import I41.Marked.Branches
public import I41.Circuit.Chart
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

/-! Linearizations and the two local orders at the marked vertices. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Marked
open Circuit

def finitePoint : Plane := (-2*lam,2/3)
def tangent : Plane := (1,-3*lam)
def transverse : Plane := (1,lam)

theorem finite_linear :
    fderiv ℝ base.eval finitePoint tangent = 0 ∧
    fderiv ℝ base.eval finitePoint transverse = (-4*lam) • transverse ∧
    det2 tangent transverse ≠ 0 ∧ -4*lam < 0 := by
  rw [(base.hasFDerivAt_eval _).fderiv]
  refine ⟨?_,?_,?_,by linarith only [lam_pos]⟩
  · apply Prod.ext <;> norm_num [QuadField.fderivCLM_apply,finitePoint,tangent,base] <;>
      nlinarith only [lam_sq]
  · apply Prod.ext <;> norm_num [QuadField.fderivCLM_apply,finitePoint,transverse,base] <;>
      nlinarith only [lam_sq]
  · simp only [det2,tangent,transverse]
    linarith only [lam_pos]

theorem finite_order :
    analyticOrderAt (fun x => (base.eval (x,parabola x)).1) (-2*lam) = 2 := by
  rw [show (fun x => (base.eval (x,parabola x)).1) = (fun x => (x+2*lam)^2/2) from
    funext parabola_speed]
  have ha : AnalyticAt ℝ (fun x => (x+2*lam)^2/2) (-2*lam) := by fun_prop (disch := norm_num)
  change _ = ((2 : ℕ) : ℕ∞)
  refine ha.analyticOrderAt_eq_natCast.mpr ⟨fun _ => 1/2,analyticAt_const,by norm_num,?_⟩
  filter_upwards with x
  rw [smul_eq_mul];ring

lemma infinity_linear (p : Plane) :
    fderiv ℝ (raw Circuit.center) 0 p = (-p.2,0) := by
  have ht : HasDerivAt (fun t : ℝ => t • p) p 0 :=
    ((hasDerivAt_id' (0:ℝ)).smul_const p).congr_deriv (one_smul _ _)
  have h := ((raw_smooth Circuit.center).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 ht
  simp only [zero_smul] at h
  have hx := (hasDerivAt_id' (0:ℝ)).mul_const p.1
  have hy := (hasDerivAt_id' (0:ℝ)).mul_const p.2
  have hD := (hx.fun_pow 3).add ((((hasDerivAt_const (0:ℝ) (1:ℝ)).sub hx).add
    (hx.fun_pow 2)).mul hy)
  have hG := hy.neg.mul ((hx.add (hx.fun_pow 2)).add (hx.mul hy))
  apply h.unique
  simpa [comp_def,raw,D,G,M,ell,R,S,Circuit.center] using hD.neg.prodMk hG

theorem nilpotent :
    fderiv ℝ (raw Circuit.center) 0 ≠ 0 ∧
    ∀ p, fderiv ℝ (raw Circuit.center) 0 (fderiv ℝ (raw Circuit.center) 0 p) = 0 := by
  constructor
  · intro h
    have he := infinity_linear (0,1)
    rw [h] at he
    have := congrArg Prod.fst he
    norm_num at this
  · intro p
    simp [infinity_linear]

def root (x : ℝ) := -x^3/(1-x+x^2)
def reduced (x : ℝ) := (raw Circuit.center (x,root x)).2

lemma den_pos (x : ℝ) : 0 < 1-x+x^2 := by nlinarith [sq_nonneg (x-1/2)]

lemma root_iff (x y : ℝ) : (raw Circuit.center (x,y)).1 = 0 ↔ y = root x := by
  simp [raw,D,M,ell,Circuit.center,root]
  rw [eq_div_iff (den_pos x).ne']
  constructor <;> intro h <;> linarith only [h]

lemma reduced_eq (x : ℝ) : reduced x = x^4/(1-x+x^2)^2 := by
  simp [reduced,raw,G,R,S,Circuit.center,root]
  field_simp [(den_pos x).ne']
  ring

theorem infinity_order : analyticOrderAt reduced 0 = 4 := by
  rw [show reduced = (fun x => x^4/(1-x+x^2)^2) from funext reduced_eq]
  have ha : AnalyticAt ℝ (fun x : ℝ => x^4/(1-x+x^2)^2) 0 := by fun_prop (disch := norm_num)
  change _ = ((4 : ℕ) : ℕ∞)
  refine ha.analyticOrderAt_eq_natCast.mpr
    ⟨fun x => 1/(1-x+x^2)^2,by fun_prop (disch := norm_num),by norm_num,?_⟩
  filter_upwards with x
  rw [smul_eq_mul];ring

lemma tangent_at_equator : HasDerivAt zΓ 0 0 := by
  have hd := (hasDerivAt_const (0:ℝ) (1:ℝ)).add ((hasDerivAt_id' (0:ℝ)).fun_pow 2)
  exact ((hd.sqrt (by norm_num)).sub_const 1).congr_deriv (by norm_num)

end I41.Marked
