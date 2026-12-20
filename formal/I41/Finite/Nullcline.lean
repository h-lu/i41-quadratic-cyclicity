module

public import I41.Finite.Contraction
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! A finite chart without a normal-form theorem. Write x = X + 1
and z = n(x) − Y, where n is the branch of the horizontal nullcline
through the finite saddle-node. The rescaled system is
x' = z, z' = force(x) + drift(x,z) z. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Finite
open Circuit I41.Count

variable (θ : Params) (x z : ℝ)

def X := x-1
def u := θ 0*X x+(X x)^2
def v := 1-(θ 3+θ 4)*X x
def disc := (v θ x)^2-4*θ 2*u θ x
def n := 2*u θ x/(v θ x+√(disc θ x))
def g := v θ x-2*θ 2*n θ x
def speed := g θ x+θ 2*z
def n₁ := (θ 0+2*X x+(θ 3+θ 4)*n θ x)/g θ x
def force := -(θ 1*X x+X x^2+X x*n θ x+θ 4*n θ x^2)/g θ x
def drift := n₁ θ x+(X x+2*θ 4*n θ x-θ 4*z-θ 2*force θ x)/speed θ x z
def point : Plane := (X x,n θ x-z)
def height (q : Plane) := n θ (q.1+1)-q.2

structure Safe : Prop where
  linear : 0 < v θ x
  positive : 0 < disc θ x
  factor : 0 < g θ x
  regular : 0 < speed θ x z

lemma point_inverse (q : Plane) : point θ (q.1+1) (height θ q) = q := by
  simp [point,X,height]

lemma n_center : n Circuit.center x = X x+(X x)^2 := by
  norm_num [n,u,v,disc,Circuit.center]

lemma g_center : g Circuit.center x = 1 := by simp [g,v,Circuit.center]
lemma speed_center : speed Circuit.center x z = 1 := by rw [speed,g_center];simp [Circuit.center]

lemma n₁_center : n₁ Circuit.center x = 1+2*X x := by
  rw [n₁,g_center];simp [Circuit.center]

lemma force_center : force Circuit.center x = (1-x)*x^2 := by
  rw [force,n_center,g_center]
  simp [Circuit.center,X]
  ring

lemma drift_center : drift Circuit.center x z = -2+3*x := by
  rw [drift,speed_center,n₁_center]
  simp [Circuit.center,X]
  ring

lemma height_center : point Circuit.center x (x^2/2) = Lower.curve 1 (X x) := by
  rw [point,n_center,Lower.curve]
  refine Prod.ext rfl ?_
  dsimp [X];ring

lemma safe_center : Safe Circuit.center x z := by
  constructor
  · simp [v,Circuit.center]
  · norm_num [disc,v,Circuit.center]
  · rw [g_center];norm_num
  · rw [speed_center];norm_num

variable {θ : Params} {x z : ℝ}

namespace Safe

lemma denom (p : Safe θ x z) : 0 < v θ x+√(disc θ x) :=
  add_pos p.linear (sqrt_pos_of_pos p.positive)

lemma nullcline (p : Safe θ x z) :
    u θ x-v θ x*n θ x+θ 2*n θ x^2 = 0 := by
  have h := p.denom
  unfold n
  field_simp
  have H : √(disc θ x)^2 = v θ x^2-4*θ 2*u θ x := sq_sqrt p.positive.le
  linear_combination u θ x * H

lemma first (p : Safe θ x z) :
    ((field θ).eval (point θ x z)).1 = speed θ x z*z := by
  have h := p.nullcline
  rw [point,field_eval]
  dsimp [speed,g]
  unfold u v at *
  linear_combination h

lemma second (p : Safe θ x z) :
    n₁ θ x*((field θ).eval (point θ x z)).1-((field θ).eval (point θ x z)).2 =
      speed θ x z*(force θ x+drift θ x z*z) := by
  have h := p.regular
  have H : force θ x*g θ x = -(θ 1*X x+X x^2+X x*n θ x+θ 4*n θ x^2) :=
    div_mul_cancel₀ _ p.factor.ne'
  rw [p.first,point,field_eval,drift]
  dsimp only
  have he : (X x+2*θ 4*n θ x-θ 4*z-θ 2*force θ x)/speed θ x z*speed θ x z =
      X x+2*θ 4*n θ x-θ 4*z-θ 2*force θ x := div_mul_cancel₀ _ h.ne'
  have hs : speed θ x z = g θ x+θ 2*z := rfl
  linear_combination -H - z*he - force θ x*hs

end Safe

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- Derivative in the last real variable, with all parameters free. -/
def pd (F : Λ → ℝ → ℝ) (k : Λ) (t : ℝ) := deriv (F k) t

lemma pd_smooth {F : Λ → ℝ → ℝ} {k : Λ} {t : ℝ}
    (hc : ContDiffAt ℝ (⊤ : ℕ∞) (uncurry F) (k,t)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (uncurry (pd F)) (k,t) := by
  have hd := (hc.of_le (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).eventually (by simp)
  have h : ContDiffAt ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ (uncurry F) p (0,1)) (k,t) :=
    (hc.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hd] with p hp
  exact ((hp.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).deriv

lemma u_cd : ContDiff ℝ (⊤ : ℕ∞) (uncurry u) := by unfold uncurry u X; fun_prop
lemma v_cd : ContDiff ℝ (⊤ : ℕ∞) (uncurry v) := by unfold uncurry v X; fun_prop
lemma disc_cd : ContDiff ℝ (⊤ : ℕ∞) (uncurry disc) := by unfold uncurry disc v u X; fun_prop

def B (q : Params × ℝ) (z : ℝ) := drift q.1 q.2 z
def V (q : Params × ℝ) (z : ℝ) := speed q.1 q.2 z

namespace Safe

lemma n_cd (p : Safe θ x z) : ContDiffAt ℝ (⊤ : ℕ∞) (uncurry n) (θ,x) :=
  ((contDiffAt_const (c:=(2:ℝ))).mul u_cd.contDiffAt).div
    (v_cd.contDiffAt.add (disc_cd.contDiffAt.sqrt p.positive.ne')) p.denom.ne'

lemma g_cd (p : Safe θ x z) : ContDiffAt ℝ (⊤ : ℕ∞) (uncurry g) (θ,x) :=
  v_cd.contDiffAt.sub ((show ContDiffAt ℝ (⊤ : ℕ∞)
    (fun q : Params × ℝ => 2*q.1 2) (θ,x) by fun_prop).mul p.n_cd)

lemma V_cd (p : Safe θ x z) : ContDiffAt ℝ (⊤ : ℕ∞) (uncurry V) ((θ,x),z) :=
  (p.g_cd.comp ((θ,x),z) (f:=Prod.fst) contDiffAt_fst).add (show ContDiffAt ℝ (⊤ : ℕ∞)
    (fun q : (Params × ℝ) × ℝ => q.1.1 2*q.2) ((θ,x),z) by fun_prop)

lemma force_cd (p : Safe θ x z) : ContDiffAt ℝ (⊤ : ℕ∞) (uncurry force) (θ,x) := by
  have h := p.n_cd
  unfold uncurry at h ⊢
  unfold force
  apply ContDiffAt.div _ p.g_cd p.factor.ne'
  unfold X
  fun_prop

lemma n₁_cd (p : Safe θ x z) : ContDiffAt ℝ (⊤ : ℕ∞) (uncurry n₁) (θ,x) := by
  have h := p.n_cd
  unfold uncurry at h ⊢
  unfold n₁
  apply ContDiffAt.div _ p.g_cd p.factor.ne'
  unfold X
  fun_prop

lemma B_cd (p : Safe θ x z) : ContDiffAt ℝ (⊤ : ℕ∞) (uncurry B) ((θ,x),z) := by
  refine (p.n₁_cd.comp ((θ,x),z) (f:=Prod.fst) contDiffAt_fst).add (ContDiffAt.div ?_ p.V_cd p.regular.ne')
  have hn := p.n_cd.comp ((θ,x),z) (f:=Prod.fst) contDiffAt_fst
  have hf := p.force_cd.comp ((θ,x),z) (f:=Prod.fst) contDiffAt_fst
  simp only [uncurry,comp_def] at hn hf
  unfold X
  fun_prop

lemma near (p : Safe θ x z) :
    ∀ᶠ q : (Params × ℝ) × ℝ in 𝓝 ((θ,x),z), Safe q.1.1 q.1.2 q.2 := by
  filter_upwards [((v_cd.contDiffAt.comp ((θ,x),z) (f:=Prod.fst) contDiffAt_fst).continuousAt.tendsto.eventually_const_lt
    p.linear),((disc_cd.contDiffAt.comp ((θ,x),z) (f:=Prod.fst) contDiffAt_fst).continuousAt.tendsto.eventually_const_lt
    p.positive),((p.g_cd.comp ((θ,x),z) (f:=Prod.fst) contDiffAt_fst).continuousAt.tendsto.eventually_const_lt
    p.factor),p.V_cd.continuousAt.tendsto.eventually_const_lt p.regular] with _ h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

end Safe

lemma Safe.derivative (p : Safe θ x z) : HasDerivAt (n θ) (n₁ θ x) x := by
  have hd : DifferentiableAt ℝ (n θ) x :=
    (p.n_cd.comp x (show ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (θ,t)) x by fun_prop)).differentiableAt
      (by simp)
  have hx : HasDerivAt X 1 x := (hasDerivAt_id' x).sub_const _
  have hu : HasDerivAt (u θ) (θ 0+2*X x) x :=
    ((hx.const_mul (θ 0)).add (hx.pow 2)).congr_deriv (by norm_num)
  have hv : HasDerivAt (v θ) (-(θ 3+θ 4)) x :=
    ((hx.const_mul (θ 3+θ 4)).const_sub 1).congr_deriv (by ring)
  have he : (fun t => u θ t-v θ t*n θ t+θ 2*n θ t^2) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(show ContinuousAt (fun t => ((θ,t),z)) x by fun_prop).tendsto.eventually
      p.near] with t ht
    exact ht.nullcline
  have h := ((hu.sub (hv.mul hd.hasDerivAt)).add
    ((hd.hasDerivAt.pow 2).const_mul (θ 2))).congr_of_eventuallyEq he.symm
  have e := h.unique (hasDerivAt_const x 0)
  refine hd.hasDerivAt.congr_deriv ((eq_div_iff p.factor.ne').mpr ?_)
  unfold g
  norm_num at e
  linear_combination -e

lemma Safe.force_deriv (p : Safe θ x z) : DifferentiableAt ℝ (force θ) x :=
  (p.force_cd.comp x (show ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (θ,t)) x by fun_prop)).differentiableAt
    (by simp)

lemma force_deriv_center (x : ℝ) : deriv (force center) x = 2*x-3*x^2 := by
  have e : force center = fun t => (1-t)*t^2 := funext force_center
  rw [e]
  exact (((hasDerivAt_id' x).const_sub 1).mul ((hasDerivAt_id' x).pow 2)).deriv.trans (by norm_num;ring)

lemma B_center (x : ℝ) : B (center,x) = fun _ => -2+3*x := funext (drift_center x)

lemma pd_center (x : ℝ) : pd B (center,x) = fun _ => 0 := by
  funext z
  simp [pd,B_center]

lemma pd₂_center (x : ℝ) : pd (pd B) (center,x) = fun _ => 0 := by
  funext z
  rw [pd,pd_center];simp

lemma pd₃_center (x : ℝ) : pd (pd (pd B)) (center,x) = fun _ => 0 := by
  funext z
  rw [pd,pd₂_center];simp

end I41.Finite
