module

public import I41.Finite.ArcTime

@[expose] public section

/-! The outgoing regular arc solved for its section height, with free
quadratic coefficients. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41.Finite
open Circuit

abbrev Transfer := Params → ℝ → ℝ

structure Turn (F : Transfer) (x y : ℝ) : Prop where
  smooth : ContDiffAt ℝ (⊤ : ℕ∞) (uncurry F) (center,x)
  val : F center x = y
  neg : deriv (F center) x < 0

namespace Turn
variable {F : Transfer} {x y : ℝ}

lemma first (p : Turn F x y) : DifferentiableAt ℝ (F center) x :=
  (p.smooth.comp x (f:=fun t => (center,t))
    (show ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (center,t)) x by fun_prop)).differentiableAt (by simp)

lemma inv (p : Turn F x y) :
    ∃ G : Transfer, Turn G y x ∧ ∀ᶠ k : Params × ℝ in 𝓝 (center,y), F k.1 (G k.1 k.2) = k.2 := by
  let H (q : (Params × ℝ) × ℝ) := F q.1.1 q.2-q.1.2
  let k := (center,y)
  have hc : ContDiffAt ℝ (⊤ : ℕ∞) H (k,x) :=
    (p.smooth.comp (k,x) (f:=fun q : (Params × ℝ) × ℝ => (q.1.1,q.2))
      (by fun_prop)).sub (show ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : (Params × ℝ) × ℝ => q.1.2) (k,x) by fun_prop)
  have hI : (fderiv ℝ H (k,x) ∘L ContinuousLinearMap.inr ℝ (Params × ℝ) ℝ).IsInvertible := by
    apply isInvertible_of_apply_one_ne_zero
    have hD := (hc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x k).prodMk (hasDerivAt_id' x))
    have he : HasDerivAt (fun t => H (k,t)) (deriv (F center) x) x :=
      p.first.hasDerivAt.sub_const _
    change fderiv ℝ H (k,x) (0,1) ≠ 0
    rw [hD.unique he]
    exact p.neg.ne
  have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  let g := hc.implicitFunction hn hI
  have hg : g k = x := hc.implicitFunction_apply_self hn hI
  have hd : ContDiffAt ℝ (⊤ : ℕ∞) g k := hc.contDiffAt_implicitFunction hn hI
  have he : ∀ᶠ q in 𝓝 k, F q.1 (g q) = q.2 := by
    filter_upwards [hc.eventually_apply_implicitFunction hn hI] with q hq
    change F q.1 (g q)-q.2 = F center x-y at hq
    rwa [p.val,sub_self,sub_eq_zero] at hq
  refine ⟨curry g,⟨hd,hg,?_⟩,he⟩
  have hi : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (center,t)) y := by fun_prop
  have hd' : DifferentiableAt ℝ (curry g center) y :=
    (hd.comp y (f:=fun t => (center,t)) hi).differentiableAt (by simp)
  have hD : HasDerivAt (F center) (deriv (F center) x) (curry g center y) := by
    change HasDerivAt _ _ (g k)
    rw [hg];exact p.first.hasDerivAt
  have hE : id =ᶠ[𝓝 y] F center ∘ (curry g center) :=
    (hi.continuousAt.tendsto.eventually he).mono fun _ hh => hh.symm
  have h₁ := ((hD.comp y hd'.hasDerivAt).congr_of_eventuallyEq hE).unique (hasDerivAt_id y)
  by_contra! ht
  exact one_pos.not_ge (h₁ ▸ mul_nonpos_of_nonpos_of_nonneg p.neg.le ht : (1:ℝ) ≤ 0)

end Turn

def arrival (b : Block) := Side.left.output b

lemma arrival_turn (b : Block) : Turn (arrival b) (zΓ b.δ) target :=
  ⟨Side.left.output_cd b,Side.left.output_val b,Side.left.output_neg b⟩

lemma departure (b : Block) :
    ∃ G : Transfer, Turn G target (zΓ b.δ) ∧
      ∀ᶠ k : Params × ℝ in 𝓝 (center,target),
        Traverse (field k.1) (ray b) (point k.1 rad k.2) (affine b.δ (G k.1 k.2)) := by
  have h : Turn (Side.right.output b) (zΓ b.δ) target :=
    ⟨Side.right.output_cd b,Side.right.output_val b,Side.right.output_neg b⟩
  obtain ⟨G,hG,he⟩ := h.inv
  have ht : Tendsto (fun q : Params × ℝ => (q.1,G q.1 q.2)) (𝓝 (center,target)) (𝓝 (Side.mid b)) := by
    rw [Side.mid,← hG.val]
    exact (continuousAt_fst.prodMk hG.smooth.continuousAt).tendsto
  refine ⟨G,hG,?_⟩
  filter_upwards [he,ht.eventually (Side.depart b)] with q h₁ h₂
  change Traverse _ _ (point q.1 rad (Side.right.output b q.1 (G q.1 q.2))) (affine b.δ (G q.1 q.2)) at h₂
  rwa [h₁] at h₂

lemma fix_coord {a x : ℝ} {f : Transfer}
    (h : ContinuousAt (uncurry f) (center,x)) :
    ContinuousAt (fun q : Params × ℝ => f q.1 x) (center,a) :=
  h.comp (g:=uncurry f) (f:=fun q : Params × ℝ => (q.1,x))
    (show ContinuousAt (fun q : Params × ℝ => (q.1,x)) (center,a) by fun_prop)

lemma enters (b : Block) :
    ∀ᶠ k : Params × ℝ in 𝓝 (center,zΓ b.δ),
      arrival b k.1 k.2 ∈ (neck k.1).input ∧
      Traverse (field k.1) (ray b) (affine (-b.δ) k.2) (point k.1 (-rad) (arrival b k.1 k.2)) := by
  have ha : ContinuousAt (fun q : Params × ℝ => (neck q.1).a 0) (center,zΓ b.δ) := by
    simp only [neck,axis_zero]
    exact fix_coord (f:=force) (x:=-rad) (a:=zΓ b.δ) (safe_center (-rad) 0).force_cd.continuousAt
  have hf := (arrival_turn b).smooth.continuousAt
  have h : (neck center).a 0/4 < uncurry (arrival b) (center,zΓ b.δ) ∧
      uncurry (arrival b) (center,zΓ b.δ) < (neck center).a 0 := by
    rw [uncurry,(arrival_turn b).val]
    simp only [neck,axis_zero,force_center]
    norm_num [rad,target]
  filter_upwards [Side.arrive b,(ha.div_const 4).tendsto.eventually_lt hf.tendsto h.1,
    hf.tendsto.eventually_lt ha.tendsto h.2] with _ h₁ h₂ h₃
  exact ⟨⟨h₂,h₃⟩,h₁⟩

end I41.Finite
