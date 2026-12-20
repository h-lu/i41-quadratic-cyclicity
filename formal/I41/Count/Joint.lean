module

public import I41.Count.Arm
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-! Local joint extensions up to the ends of the closed time interval.
Rescaling the time in the equation allows both endpoints, including time
zero, without assuming a global flow through the singular locus. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
open Circuit Lower

def Joint (I : Set ℝ) (y : ℝ → ℝ → ℝ) (t h : ℝ) :=
  ∃ F : Plane → ℝ, ContDiffAt ℝ (⊤ : ℕ∞) F (t,h) ∧
    ∀ᶠ q in 𝓝 (t,h), q.1 ∈ I → y q.1 q.2 = F q

def stretch (b : Block) (θ : Params) (q : ℝ × Plane) : Plane := q.1 • liftODE b (θ,q.2)

def strip (b : Block) (θ : Params) := {q : ℝ × Plane | (θ,q.2) ∈ domain b}

lemma stretch_smooth (b : Block) (θ : Params) :
    ContDiffOn ℝ (⊤ : ℕ∞) (stretch b θ) (strip b θ) := by
  exact contDiffOn_fst.smul ((lift_smooth b).comp
    (show ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × Plane => (θ,q.2)) (strip b θ) by fun_prop)
    (fun _ h => h))

lemma strip_open (b : Block) (θ : Params) : IsOpen (strip b θ) :=
  (domain_open b).preimage (show Continuous (fun q : ℝ × Plane => (θ,q.2)) by fun_prop)

variable {b : Block} {θ : Params} {h t : ℝ} {u : ℝ → ℝ}

lemma times_unit (ht : t ∈ Lower.T) : MapsTo (fun x => t*x) Lower.T Lower.T :=
  fun _ hx => ⟨mul_nonneg ht.1 hx.1,(mul_le_of_le_one_left hx.1 ht.2).trans hx.2⟩

abbrev Stretched (b : Block) (θ : Params) (t h : ℝ) (u : ℝ → ℝ) :=
  ParametricODESolution 0 1 (stretch b θ) (strip b θ) t (0,h)
    (fun x => (t*x,u (t*x)))

lemma stretched_exists (p : Graph b θ h u) (ht : t ∈ Lower.T) : Nonempty (Stretched b θ t h u) := by
  refine exists_parametricODESolution le_rfl zero_le_one (strip_open b θ) (stretch_smooth b θ)
    (fun x hx => p.lift_mem _ (times_unit ht hx)) (by simp [p.init]) ?_
  intro x hx
  have h₁ := ((hasDerivAt_id' x).const_mul t).hasDerivWithinAt (s := Lower.T)
  have h₂ := (p.ode _ (times_unit ht hx)).comp x h₁ (times_unit ht)
  exact (h₁.prodMk h₂).congr_deriv (Prod.ext (by rfl) (by simp [stretch,liftODE,mul_comm]))

lemma stretched_unique {c a : ℝ} {y : ℝ → Plane} (ht : c ∈ Lower.T)
    (p : Graph b θ a u) (hi : y 0 = (0,a)) (hm : ∀ x ∈ Lower.T, (c,y x) ∈ strip b θ)
    (hd : ∀ x ∈ Lower.T, HasDerivWithinAt y (stretch b θ (c,y x)) Lower.T x) :
    (y 1).2 = u c := by
  have hx : EqOn (fun x => (y x).1) (fun x => c*x) Lower.T := by
    apply equal_on_unit (w := fun _ => c) (by simp [hi])
    · intro x h
      have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt x (hd x h)
      exact h₁.congr_deriv (by simp [stretch,liftODE])
    · intro x _
      exact (((hasDerivAt_id' x).const_mul c).congr_deriv (mul_one _)).hasDerivWithinAt
  let g := fun x z => c * velocity b θ (c*x) z
  have hn : ∀ x z, 0 < D θ (b.x (c*x)) z → Nice g (x,z) := by
    intro x z hz
    have hcd : ContDiffAt ℝ 1 (fun q : Plane => (c*q.1,q.2)) (x,z) := by fun_prop
    have hv : ContDiffAt ℝ 1 (uncurry (velocity b θ))
        ((fun q : Plane => (c*q.1,q.2)) (x,z)) := velocity_nice hz
    have hw := hv.comp (x,z) hcd
    exact (contDiffAt_const (c := c)).mul hw
  have hy : RegularSol g a (fun x => (y x).2) := by
    refine ⟨⟨by simp [hi],?_⟩,?_⟩
    · intro x h
      have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt x (hd x h)
      have he : (y x).1 = c*x := hx h
      exact h₂.congr_deriv (by simp [stretch,liftODE,he,g])
    · intro x h
      have he : (y x).1 = c*x := hx h
      exact hn _ _ (by rw [← he]; exact (hm x h).2)
  have hu : RegularSol g a (fun x => u (c*x)) := by
    refine ⟨⟨by simp [p.init],?_⟩,fun x h => hn _ _ (p.speed _ (times_unit ht h))⟩
    intro x h
    have hx' := ((hasDerivAt_id' x).const_mul c).hasDerivWithinAt (s := Lower.T)
    exact ((p.ode _ (times_unit ht h)).comp x hx' (times_unit ht)).congr_deriv
      (by simp [g,mul_comm])
  simpa using hy.unique hu one_T

lemma joint_path (p : Graph b θ h u) (ht : t ∈ Lower.T) :
    Joint Lower.T (fun t h => path b θ h t) t h := by
  obtain ⟨s⟩ := stretched_exists p ht
  let j := fun q : Plane => (q.1,((0:ℝ),q.2))
  have hj : ContDiffAt ℝ (⊤ : ℕ∞) j (t,h) := by unfold j; fun_prop
  let F := fun q => (s.solMap (j q) ⟨1,one_T⟩).2
  have hc : ContDiffAt ℝ (⊤ : ℕ∞) F (t,h) :=
    ((evalCLM (K := Lower.T) (E := Plane) ⟨1,one_T⟩).contDiff.contDiffAt.comp (t,h)
      (s.contDiff_solMap.comp (t,h) hj)).snd
  refine ⟨F,hc,?_⟩
  have H := hj.continuousAt.tendsto.eventually
    (s.solMap_zero.and (s.solMap_derivWithin.and s.solMap_mem))
  have hG := (continuousAt_snd (p := (t,h))).tendsto.eventually p.open_input
  filter_upwards [H,hG] with q Hq hq
  intro ht'
  obtain ⟨h₀,hd,hm⟩ := Hq
  let y := fun x => s.solMap (j q) (clampIcc 0 1 zero_le_one x)
  have he (x : Lower.T) : y x = s.solMap (j q) x := by
    unfold y
    rw [show clampIcc 0 1 zero_le_one x = x from Subtype.ext (clampIcc_of_mem _ x.2)]
  have hi : y 0 = (0,q.2) := (he ⟨0,zero_T⟩).trans (h₀ le_rfl zero_le_one)
  have hy : ∀ x ∈ Lower.T, (q.1,y x) ∈ strip b θ := by
    intro x hx
    simpa only [← he ⟨x,hx⟩] using hm ⟨x,hx⟩
  have hy' : ∀ x ∈ Lower.T, HasDerivWithinAt y (stretch b θ (q.1,y x)) Lower.T x := by
    intro x hx
    exact (hd zero_le_one ⟨x,hx⟩).congr_deriv (by
      change stretch b θ (q.1,s.solMap (j q) ⟨x,hx⟩) = _
      rw [← he ⟨x,hx⟩])
  exact (stretched_unique ht' hq hi hy hy').symm.trans (congrArg Prod.snd (he ⟨1,one_T⟩))

end I41.Count
