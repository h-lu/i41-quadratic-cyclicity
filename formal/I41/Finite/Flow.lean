module

public import I41.Count.Partial

@[expose] public section

/-! Local existence, uniqueness and smooth dependence around a
specified regular scalar graph. Both ends of the unit interval are
included. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Finite
open Lower Circuit I41.Count

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]

def combined (f : Λ → RHS) (q : Λ × Plane) := f q.1 q.2.1 q.2.2
def lifted (f : Λ → RHS) (q : Λ × Plane) : Plane := (1,combined f q)

structure Smooth (f : Λ → RHS) (D : Set (Λ × Plane)) : Prop where
  isOpen : IsOpen D
  cd : ContDiffOn ℝ (⊤ : ℕ∞) (combined f) D

structure Graph (f : Λ → RHS) (D : Set (Λ × Plane)) (k : Λ) (a : ℝ) (u : ℝ → ℝ) : Prop
    extends Sol (f k) a u where
  smooth : Smooth f D
  mem : ∀ t ∈ T, (k,t,u t) ∈ D

variable {f : Λ → RHS} {D : Set (Λ × Plane)} {k : Λ} {a t : ℝ} {u : ℝ → ℝ}

omit [CompleteSpace Λ] in
lemma Smooth.nice (s : Smooth f D) {z : ℝ} (h : (k,t,z) ∈ D) : Nice (f k) (t,z) := by
  have hc := s.cd.contDiffAt (s.isOpen.mem_nhds h)
  exact (hc.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp (t,z)
    (show ContDiffAt ℝ 1 (fun q : Plane => (k,q)) (t,z) by fun_prop)

namespace Graph

omit [CompleteSpace Λ] in
lemma regular (p : Graph f D k a u) : RegularSol (f k) a u :=
  ⟨p.toSol,fun _ ht => p.smooth.nice (p.mem _ ht)⟩

omit [CompleteSpace Λ] in
lemma canonical (p : Graph f D k a u) : Graph f D k a (solve (f k) a) := by
  refine ⟨(solve_spec ⟨u,p.regular⟩).toSol,p.smooth,fun t ht => ?_⟩
  rw [p.regular.solve_eq ht]; exact p.mem t ht

abbrev Lift (f : Λ → RHS) (D : Set (Λ × Plane)) (k : Λ) (a : ℝ) (u : ℝ → ℝ) :=
  ParametricODESolution 0 1 (lifted f) D k (0,a) (fun t => (t,u t))

lemma lift (p : Graph f D k a u) : Nonempty (Lift f D k a u) := by
  refine exists_parametricODESolution le_rfl zero_le_one p.smooth.isOpen
    (contDiffOn_const.prodMk p.smooth.cd) p.mem (by simp [p.init]) ?_
  intro t ht
  exact (hasDerivAt_id' t).hasDerivWithinAt.prodMk (p.ode t ht)

lemma lift_near (p : Graph f D k a u) (s : Lift f D k a u) : ∀ᶠ q in 𝓝 (k,(0,a)),
    q.2.1 = 0 → Graph f D q.1 q.2.2 (solve (f q.1) q.2.2) ∧
      ∀ t : T, solve (f q.1) q.2.2 t = (s.solMap q t).2 := by
  filter_upwards [s.solMap_zero,s.solMap_derivWithin,s.solMap_mem] with q h₀ hd hm
  intro hq
  let y := fun t => s.solMap q (clampIcc 0 1 zero_le_one t)
  have he (t : T) : y t = s.solMap q t := by
    unfold y
    rw [show clampIcc 0 1 zero_le_one t = t from Subtype.ext (clampIcc_of_mem _ t.2)]
  have hi : y 0 = q.2 := (he ⟨0,zero_T⟩).trans (h₀ le_rfl zero_le_one)
  have hfst : EqOn (fun t => (y t).1) id T := by
    apply equal_on_unit (w := fun _ => 1) (by simp [hi,hq])
    · intro t ht
      exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
        (hd zero_le_one ⟨t,ht⟩)
    · intro t _
      exact (hasDerivAt_id t).hasDerivWithinAt
  have hg : Graph f D q.1 q.2.2 (fun t => (y t).2) := by
    refine ⟨⟨by simp [hi],?_⟩,p.smooth,?_⟩
    · intro t ht
      have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
        (hd zero_le_one ⟨t,ht⟩)
      refine h.congr_deriv ?_
      change f q.1 (s.solMap q ⟨t,ht⟩).1 (s.solMap q ⟨t,ht⟩).2 = _
      rw [← he ⟨t,ht⟩]
      exact congrArg (fun x => f q.1 x (y t).2) (hfst ht)
    · intro t ht
      have h := hm ⟨t,ht⟩
      rw [← he ⟨t,ht⟩] at h
      exact (show y t = (t,(y t).2) from Prod.ext (hfst ht) rfl) ▸ (show (q.1,y t) ∈ D from h)
  exact ⟨hg.canonical,fun t => (hg.regular.solve_eq t.2).trans (congrArg Prod.snd (he t))⟩

lemma persistence (p : Graph f D k a u) :
    (∀ᶠ q : Λ × ℝ in 𝓝 (k,a), Graph f D q.1 q.2 (solve (f q.1) q.2)) ∧
    (∀ t ∈ T, ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Λ × ℝ => solve (f q.1) q.2 t) (k,a)) := by
  obtain ⟨s⟩ := p.lift
  let j := fun q : Λ × ℝ => (q.1,((0:ℝ),q.2))
  have hj : ContDiffAt ℝ (⊤ : ℕ∞) j (k,a) := by unfold j; fun_prop
  have H := hj.continuousAt.tendsto.eventually (p.lift_near s)
  refine ⟨H.mono (fun _ h => (h rfl).1),fun t ht => ?_⟩
  have h : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q => (s.solMap (j q) ⟨t,ht⟩).2) (k,a) :=
    ((evalCLM (K := T) (E := Plane) ⟨t,ht⟩).contDiff.contDiffAt.comp (k,a)
      (s.contDiff_solMap.comp (k,a) hj)).snd
  exact h.congr_of_eventuallyEq (H.mono fun _ hq => (hq rfl).2 ⟨t,ht⟩)

end Graph

namespace Graph

def rescale (f : Λ → RHS) (k : Λ) (s t z : ℝ) := s*f k (s*t) z
def region (D : Set (Λ × Plane)) (k : Λ) := {q : ℝ × Plane | (k,q.1*q.2.1,q.2.2) ∈ D}

omit [CompleteSpace Λ] in
lemma rescaled (p : Graph f D k a u) (ht : t ∈ T) :
    Graph (rescale f k) (region D k) t a (fun v => u (t*v)) := by
  let j (q : ℝ × Plane) := (k,q.1*q.2.1,q.2.2)
  have hj : ContDiff ℝ (⊤ : ℕ∞) j := by unfold j;fun_prop
  have hs : Smooth (rescale f k) (region D k) :=
    ⟨p.smooth.isOpen.preimage hj.continuous,
      contDiffOn_fst.mul (p.smooth.cd.comp hj.contDiffOn (fun _ h => h))⟩
  refine ⟨⟨by simp [p.init],?_⟩,hs,fun _ hv => p.mem _ (times_unit ht hv)⟩
  intro v hv
  have hd := ((hasDerivAt_id' v).const_mul t).hasDerivWithinAt (s:=T)
  exact ((p.ode _ (times_unit ht hv)).comp v hd (times_unit ht)).congr_deriv
    (by simp [rescale,mul_comm])

lemma joint (p : Graph f D k a u) (ht : t ∈ T) :
    Joint T (fun t z => solve (f k) z t) t a := by
  let F (q : Plane) := solve (rescale f k q.1) q.2 1
  have H := (p.rescaled ht).persistence.2 1 one_T
  refine ⟨F,H,?_⟩
  filter_upwards [(show ContinuousAt (fun q : Plane => (k,q.2)) (t,a) by fun_prop).tendsto.eventually
    p.persistence.1] with q hq
  intro hs
  have he := (hq.rescaled hs).regular.solve_eq one_T
  simpa only [F,mul_one] using he.symm

lemma open_input (p : Graph f D k a u) :
    ∀ᶠ z in 𝓝 a, Graph f D k z (solve (f k) z) :=
  (show ContinuousAt (fun z => (k,z)) a by fun_prop).tendsto.eventually p.persistence.1

lemma trace (p : Graph f D k a u) :
    ∀ᶠ q : Λ × ℝ in 𝓝 (k,a), ∀ t ∈ T, (q.1,t,solve (f q.1) q.2 t) ∈ D :=
  p.persistence.1.mono fun _ h => h.mem

end Graph

end I41.Finite
