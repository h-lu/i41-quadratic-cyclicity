module

public import I41.Circuit.Chart

@[expose] public section

/-! A twelve-dimensional implicit equation for reducing an arbitrary
quadratic field near the canonical base. Six evaluation points determine
both quadratic polynomials exactly. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41.Reduction
open Circuit

abbrev Data := Fin 6 → Plane
abbrev Aff := Plane ≃ᵃ[ℝ] Plane
def origin := field Circuit.center

/-- The pairs encode the translation, the two columns of L−I, (ν−1,A−1),
(C−1,μ₁), and (μ₂,μ₃) in this order. -/
def lin (k : Data) (p : Plane) : Plane :=
  (p.1+(k 1).1*p.1+(k 2).1*p.2,p.2+(k 1).2*p.1+(k 2).2*p.2)
def act (k : Data) (p : Plane) : Plane := k 0+lin k p
def scale (k : Data) := 1+(k 3).1
def parameters (k : Data) : Params :=
  ![1+(k 3).2,1+(k 4).1,(k 4).2,(k 5).1,(k 5).2]

def nodes : Data := ![(0,0),(1,0),(-1,0),(0,1),(0,-1),(1,1)]

def balance (F : QuadField) (k : Data) (p : Plane) :=
  scale k • (field (parameters k)).eval (act k p) - lin k (F.eval p)

def equations (p : QuadField × Data) : Data := fun i => balance p.1 p.2 (nodes i)

lemma six {F G : QuadField} (h : ∀ i, F.eval (nodes i) = G.eval (nodes i)) : F = G := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  have h₄ := h 4
  have h₅ := h 5
  norm_num [QuadField.eval,nodes] at h₀ h₁ h₂ h₃ h₄ h₅
  ext <;> linarith

lemma lin_zero (p : Plane) : lin 0 p = p := by simp [lin]
lemma act_zero (p : Plane) : act 0 p = p := by simp [act,lin_zero]
lemma scale_zero : scale 0 = 1 := by simp [scale]
lemma parameters_zero : parameters 0 = Circuit.center := by simp [parameters,Circuit.center]

lemma equations_zero : equations (origin,0) = 0 := by
  funext i
  simp [equations,balance,scale_zero,parameters_zero,origin,act_zero,lin_zero]

lemma scale_cont : Continuous scale := by unfold scale;fun_prop
lemma parameters_cont : Continuous parameters := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [parameters] <;> fun_prop
lemma lin_cont (p : Plane) : Continuous (fun k => lin k p) := by unfold lin;fun_prop
lemma act_cont (p : Plane) : Continuous (fun k => act k p) := by
  exact (continuous_apply _).add (lin_cont p)

lemma field_smooth : ContDiff ℝ (⊤ : ℕ∞) field := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun θ : Params => QuadField.toFinCLE.symm
    ![0,θ 0,-1,1,θ 3+θ 4,θ 2,0,θ 1,0,1,1,θ 4])
  refine QuadField.toFinCLE.symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

lemma parameters_smooth : ContDiff ℝ (⊤ : ℕ∞) parameters := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i <;> simp [parameters] <;> fun_prop

lemma equations_smooth : ContDiff ℝ (⊤ : ℕ∞) equations := by
  refine contDiff_pi.mpr fun i => ?_
  let p := nodes i
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun q : QuadField × Data => q.1.eval p) :=
    (QuadField.contDiff_eval _).comp (f:=fun q : QuadField × Data => (q.1,p)) (contDiff_fst.prodMk contDiff_const)
  have hA : ContDiff ℝ (⊤ : ℕ∞) (fun q : QuadField × Data => act q.2 p) := by
    unfold act lin;fun_prop
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fun q : QuadField × Data =>
      (field (parameters q.2)).eval (act q.2 p)) :=
    (QuadField.contDiff_eval _).comp (f:=fun q : QuadField × Data => (field (parameters q.2),act q.2 p))
      (((field_smooth.comp parameters_smooth).comp contDiff_snd).prodMk hA)
  have hL : ContDiff ℝ (⊤ : ℕ∞) (fun q : QuadField × Data => lin q.2 (q.1.eval p)) := by
    unfold lin
    exact (((h.fst.add (ContDiff.mul (by fun_prop) h.fst)).add
      (ContDiff.mul (by fun_prop) h.snd))).prodMk
      ((h.snd.add (ContDiff.mul (by fun_prop) h.fst)).add (ContDiff.mul (by fun_prop) h.snd))
  exact ((show ContDiff ℝ (⊤ : ℕ∞) (fun q : QuadField × Data => scale q.2) by
    unfold scale;fun_prop).smul hF).sub hL

end I41.Reduction
