module

public import I41.Reduction.Slice

@[expose] public section

/-! Compute the twelve linear conditions by varying all components of the
affine map, time and vector-field parameters on one arbitrary line. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41.Reduction
open Circuit

def changeL (k : Data) (p : Plane) : Plane :=
  ((k 1).1*p.1+(k 2).1*p.2,(k 1).2*p.1+(k 2).2*p.2)
def shift (k : Data) (p : Plane) : Plane := k 0+changeL k p

def variation (k : Data) (p : Plane) : Plane :=
  let x := p.1
  let y := p.2
  let a := (shift k p).1
  let b := (shift k p).2
  ((k 3).2*x+a-b+2*x*a+((k 5).1+(k 5).2)*x*y+(k 4).2*y^2,
   (k 4).1*x+a+2*x*a+a*y+x*b+(k 5).2*y^2)

def column (k : Data) (p : Plane) : Plane :=
  (k 3).1 • origin.eval p+variation k p-changeL k (origin.eval p)

lemma lin_line (k : Data) (p : Plane) (t : ℝ) : lin (t • k) p = p+t • changeL k p := by
  ext <;> simp [lin,changeL] <;> ring

lemma act_line (k : Data) (p : Plane) (t : ℝ) : act (t • k) p = p+t • shift k p := by
  rw [act,lin_line,shift,smul_add]
  simp only [Pi.smul_apply];abel

lemma lin_d (k : Data) (p : Plane) :
    HasDerivAt (fun t : ℝ => lin (t • k) p) (changeL k p) 0 := by
  simp only [lin_line]
  exact (((hasDerivAt_id' (0:ℝ)).smul_const (changeL k p)).const_add p).congr_deriv (one_smul _ _)

lemma act_d (k : Data) (p : Plane) :
    HasDerivAt (fun t : ℝ => act (t • k) p) (shift k p) 0 := by
  simp only [act_line]
  exact (((hasDerivAt_id' (0:ℝ)).smul_const (shift k p)).const_add p).congr_deriv (one_smul _ _)

lemma line_d (a b : ℝ) : HasDerivAt (fun t => a+t*b) b 0 :=
  (((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a).congr_deriv (one_mul _)

lemma scale_d (k : Data) : HasDerivAt (fun t : ℝ => scale (t • k)) (k 3).1 0 :=
  line_d 1 _

lemma variation_d (k : Data) (p : Plane) :
    HasDerivAt (fun t : ℝ => (field (parameters (t • k))).eval (act (t • k) p))
      (variation k p) 0 := by
  let X (t : ℝ) := (act (t • k) p).1
  let Y (t : ℝ) := (act (t • k) p).2
  have hx : HasDerivAt X (shift k p).1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (act_d k p)
  have hy : HasDerivAt Y (shift k p).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (act_d k p)
  have ha := line_d 1 (k 3).2
  have hc := line_d 1 (k 4).1
  have hu := (hasDerivAt_id' (0:ℝ)).mul_const (k 4).2
  have hv := (hasDerivAt_id' (0:ℝ)).mul_const (k 5).1
  have hw := (hasDerivAt_id' (0:ℝ)).mul_const (k 5).2
  have hf := (((((ha.mul hx).sub hy).add (hx.pow 2)).add
    (((hv.add hw).mul hx).mul hy)).add (hu.mul (hy.pow 2)))
  have hg := ((((hc.mul hx).add (hx.pow 2)).add (hx.mul hy)).add (hw.mul (hy.pow 2)))
  have he (t : ℝ) : (field (parameters (t • k))).eval (act (t • k) p) =
      ((1+t*(k 3).2)*X t-Y t+X t^2+(t*(k 5).1+t*(k 5).2)*X t*Y t+t*(k 4).2*Y t^2,
       (1+t*(k 4).1)*X t+X t^2+X t*Y t+t*(k 5).2*Y t^2) :=
    field_eval (parameters (t • k)) (X t) (Y t)
  simp only [he]
  refine (hf.prodMk hg).congr_deriv ?_
  apply Prod.ext <;> simp [X,Y,variation,act_zero]; ring

lemma balance_d (k : Data) (p : Plane) :
    HasDerivAt (fun t : ℝ => balance origin (t • k) p) (column k p) 0 := by
  refine (((scale_d k).smul (variation_d k p)).sub (lin_d k (origin.eval p))).congr_deriv ?_
  simp [column,scale_zero,parameters_zero,act_zero,origin,add_comm]

def linearization : Data →L[ℝ] Data :=
  fderiv ℝ equations (origin,0) ∘L ContinuousLinearMap.inr ℝ QuadField Data

lemma linearization_apply (k : Data) (i : Fin 6) : linearization k i = column k (nodes i) := by
  have h₁ : HasDerivAt (fun t : ℝ => (origin,t • k)) ((0:QuadField),k) 0 :=
    (hasDerivAt_const 0 origin).prodMk
      (((hasDerivAt_id' (0:ℝ)).smul_const k).congr_deriv (one_smul _ _))
  have h₂ := (equations_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 h₁
  simp only [zero_smul] at h₂
  exact (hasDerivAt_pi.mp h₂ i).unique (balance_d k (nodes i))

set_option maxHeartbeats 800000 in
lemma trivial_kernel {k : Data} (hk : linearization k = 0) : k = 0 := by
  have h (i : Fin 6) : column k (nodes i) = 0 := by rw [← linearization_apply,hk];rfl
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  have h₄ := And.intro (congrArg Prod.fst (h 4)) (congrArg Prod.snd (h 4))
  have h₅ := h 5
  norm_num [nodes,column,variation,shift,changeL,origin,field_center,Lower.canonical_eval,
    Prod.mk_eq_zero] at h₀ h₁ h₂ h₃ h₄ h₅
  funext i
  apply Prod.ext <;> fin_cases i <;> norm_num <;> linarith only [h₀,h₁,h₂,h₃,h₄,h₅]

lemma invertible : linearization.IsInvertible := by
  have hi : Injective linearization := by
    intro v u hu
    exact sub_eq_zero.mp (trivial_kernel (by rw [map_sub,hu,sub_self]))
  have hb : Bijective linearization.toLinearMap :=
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  let e := (LinearEquiv.ofBijective linearization.toLinearMap hb).toContinuousLinearEquiv
  exact ⟨e,rfl⟩

/-- Local existence, smoothness and uniqueness of the parameter tuple
for every quadratic field in the twelve-dimensional coefficient space. -/
theorem local_slice :
    ∃ f : QuadField → Data, f origin = 0 ∧ ContDiffAt ℝ (⊤ : ℕ∞) f origin ∧
      (∀ᶠ F in 𝓝 origin, equations (F,f F) = 0) ∧
      (∀ᶠ q in 𝓝 (origin,(0:Data)), equations q = 0 ↔ f q.1 = q.2) := by
  have hc := equations_smooth.contDiffAt (x:=(origin,0))
  have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hc.implicitFunction hn invertible,hc.implicitFunction_apply_self hn invertible,
    hc.contDiffAt_implicitFunction hn invertible,?_,?_⟩
  · simpa only [equations_zero] using hc.eventually_apply_implicitFunction hn invertible
  · simpa only [equations_zero] using hc.eventually_apply_eq_iff_implicitFunction hn invertible

end I41.Reduction
