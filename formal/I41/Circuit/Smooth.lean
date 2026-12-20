module

public import I41.Circuit.Comparison

@[expose] public section

/-! Openness, smooth endpoint maps, and strict positivity of the height
variation by Liouville's formula for the autonomous lift (1, velocity). -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Circuit
open Lower

def domain (b : Block) : Set (Params × Plane) :=
  {q | 0 < q.2.2 ∧ 0 < D q.1 (b.x q.2.1) q.2.2}

def liftODE (b : Block) (q : Params × Plane) : Plane :=
  (1,velocity b q.1 q.2.1 q.2.2)

lemma domain_open (b : Block) : IsOpen (domain b) := by
  have hc : Continuous (fun q : Params × Plane => D q.1 (b.x q.2.1) q.2.2) := by
    unfold D M ell Block.x
    fun_prop
  exact (isOpen_lt (continuous_const (y := (0:ℝ))) (show Continuous
    (fun q : Params × Plane => q.2.2) by fun_prop)).inter
    (isOpen_lt (continuous_const (y := (0:ℝ))) hc)

lemma lift_smooth (b : Block) : ContDiffOn ℝ (⊤ : ℕ∞) (liftODE b) (domain b) := by
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Params × Plane => D q.1 (b.x q.2.1) q.2.2)
      (domain b) := by unfold D M ell Block.x; fun_prop
  unfold liftODE velocity
  exact contDiffOn_const.prodMk ((show ContDiffOn ℝ (⊤ : ℕ∞)
    (fun q : Params × Plane => -(2*b.δ)*q.2.2*G q.1 (b.x q.2.1) q.2.2) (domain b) by
      unfold G R S Block.x; fun_prop).div hd (fun _ hq => hq.2.ne'))

abbrev Lift (b : Block) (θ : Params) (a : ℝ) (u : ℝ → ℝ) :=
  ParametricODESolution 0 1 (liftODE b) (domain b) θ (0,a) (fun t => (t,u t))

variable {b : Block} {θ : Params} {a : ℝ} {u : ℝ → ℝ}

lemma Graph.lift_mem (p : Graph b θ a u) (t : ℝ) (ht : t ∈ T) :
    (θ,(t,u t)) ∈ domain b := ⟨p.positive _ ht,p.speed _ ht⟩

lemma Graph.lift (p : Graph b θ a u) : Nonempty (Lift b θ a u) := by
  refine exists_parametricODESolution le_rfl zero_le_one (domain_open b) (lift_smooth b)
    p.lift_mem (by simp [p.init]) ?_
  intro t ht
  exact (hasDerivAt_id' t).hasDerivWithinAt.prodMk (p.ode t ht)

lemma lift_near (s : Lift b θ a u) : ∀ᶠ q in 𝓝 (θ,(0,a)),
    (∀ t : T, (s.solMap q t).1 = q.2.1+t.val) ∧
    (q.2.1 = 0 → Graph b q.1 q.2.2 (path b q.1 q.2.2) ∧
      ∀ t : T, path b q.1 q.2.2 t = (s.solMap q t).2) := by
  filter_upwards [s.solMap_zero,s.solMap_derivWithin,s.solMap_mem] with q h₀ hd hm
  let y := fun t => s.solMap q (clampIcc 0 1 zero_le_one t)
  have he (t : T) : y t = s.solMap q t := by
    unfold y
    rw [show clampIcc 0 1 zero_le_one t = t from Subtype.ext (clampIcc_of_mem _ t.2)]
  have hi : y 0 = q.2 := (he ⟨0,zero_T⟩).trans (h₀ le_rfl zero_le_one)
  have hfst : EqOn (fun t => (y t).1) (fun t => q.2.1+t) T := by
    apply equal_on_unit (w := fun _ => 1) (by simp [hi])
    · intro t ht
      exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
        (hd zero_le_one ⟨t,ht⟩)
    · intro t _
      exact ((hasDerivAt_id' t).const_add _).hasDerivWithinAt
  have he₁ : ∀ t : T, (s.solMap q t).1 = q.2.1+t.val := by
    intro t
    exact (congrArg Prod.fst (he t).symm).trans (hfst t.2)
  refine ⟨he₁,fun hq => ?_⟩
  have hm' (t : ℝ) (ht : t ∈ T) : (q.1,(t,(y t).2)) ∈ domain b := by
    have hs := hm ⟨t,ht⟩
    have hx : (y t).1 = t := by simpa only [hq,zero_add] using hfst ht
    rw [← he ⟨t,ht⟩] at hs
    exact (show (y t) = (t,(y t).2) from Prod.ext hx rfl) ▸
      (show (q.1,y t) ∈ domain b from hs)
  have hg : Graph b q.1 q.2.2 (fun t => (y t).2) := by
    refine ⟨⟨by simp [hi],?_⟩,fun t ht => (hm' t ht).1,fun t ht => (hm' t ht).2⟩
    intro t ht
    have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
        (hd zero_le_one ⟨t,ht⟩)
    refine h.congr_deriv ?_
    change velocity b q.1 (s.solMap q ⟨t,ht⟩).1 (s.solMap q ⟨t,ht⟩).2 = _
    rw [he₁,hq,zero_add,← he ⟨t,ht⟩]
  exact ⟨hg.canonical,fun t => (hg.path_eq t.2).trans (congrArg Prod.snd (he t))⟩

lemma Graph.open_smooth (p : Graph b θ a u) :
    (∀ᶠ q : Params × ℝ in 𝓝 (θ,a), Graph b q.1 q.2 (path b q.1 q.2)) ∧
    (∀ t ∈ T, ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Params × ℝ => path b q.1 q.2 t) (θ,a)) := by
  obtain ⟨s⟩ := p.lift
  let j := fun q : Params × ℝ => (q.1,((0:ℝ),q.2))
  have hj : ContDiffAt ℝ (⊤ : ℕ∞) j (θ,a) := by unfold j; fun_prop
  have H := hj.continuousAt.tendsto.eventually (lift_near s)
  refine ⟨H.mono (fun _ h => (h.2 rfl).1),fun t ht => ?_⟩
  have h : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q => (s.solMap (j q) ⟨t,ht⟩).2) (θ,a) :=
    ((evalCLM (K := T) (E := Plane) ⟨t,ht⟩).contDiff.contDiffAt.comp (θ,a)
      (s.contDiff_solMap.comp (θ,a) hj)).snd
  exact h.congr_of_eventuallyEq (H.mono fun _ hq => (hq.2 rfl).2 ⟨t,ht⟩)



def traceAlong (b : Block) (θ : Params) (u : ℝ → ℝ) (s : ℝ) :=
  trace2 (fderiv ℝ (fun y => liftODE b (θ,y)) (s,u s))

lemma Graph.variation (p : Graph b θ a u) {t : ℝ} (ht : t ∈ T) :
    HasDerivAt (fun h => path b θ h t)
      (exp (∫ s in (0:ℝ)..t, traceAlong b θ u s)) a := by
  obtain ⟨s⟩ := p.lift
  let F := fun x : Plane => s.solMap (θ,x) ⟨t,ht⟩
  let L := fderiv ℝ F (0,a)
  have hF : DifferentiableAt ℝ F (0,a) :=
    (evalCLM (K := T) (E := Plane) ⟨t,ht⟩).differentiableAt.comp (0,a)
      ((s.contDiff_solMap.differentiableAt (by simp)).comp (0,a)
        ((differentiableAt_const θ).prodMk differentiableAt_id))
  have he : (fun x : Plane => (F x).1) =ᶠ[𝓝 (0,a)] (fun x => x.1+t) := by
    have H := (show ContinuousAt (fun x : Plane => (θ,x)) (0,a) by fun_prop).tendsto
      |>.eventually (lift_near s)
    exact H.mono fun _ h => h.1 ⟨t,ht⟩
  have hx : ∀ w : Plane, (L w).1 = w.1 := by
    intro w
    let π₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
    have hl : HasFDerivAt (fun x => (F x).1) (π₁.comp L) (0,a) :=
      π₁.hasFDerivAt.comp (0,a) hF.hasFDerivAt
    have hr : HasFDerivAt (fun x => (F x).1) π₁ (0,a) :=
      (π₁.hasFDerivAt.add_const t).congr_of_eventuallyEq he
    exact congrArg (fun M => M w) (hl.unique hr)
  have hdet : det2 (L (1,0)) (L (0,1)) = exp (∫ x in (0:ℝ)..t, traceAlong b θ u x) :=
    liouville_formula le_rfl zero_le_one (domain_open b) (lift_smooth b) p.lift_mem s ht
  rw [det2,hx,hx] at hdet
  simp only [one_mul,mul_zero,sub_zero] at hdet
  have hd : HasDerivAt (fun h => (F (0,h)).2) (L (0,1)).2 a :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt a
      (hF.hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_const a (0:ℝ)).prodMk (hasDerivAt_id' a)))
  have H := (show ContinuousAt (fun h : ℝ => (θ,((0:ℝ),h))) a by fun_prop).tendsto
    |>.eventually (lift_near s)
  exact (hd.congr_deriv hdet).congr_of_eventuallyEq (H.mono fun _ h => (h.2 rfl).2 ⟨t,ht⟩)

lemma Graph.open_input (p : Graph b θ a u) :
    ∀ᶠ h in 𝓝 a, Graph b θ h (path b θ h) :=
  (show ContinuousAt (fun h => (θ,h)) a by fun_prop).tendsto.eventually p.open_smooth.1

lemma Graph.smooth (p : Graph b θ a u) {t : ℝ} (ht : t ∈ T) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun h => path b θ h t) a :=
  (p.open_smooth.2 t ht).comp a (show ContDiffAt ℝ (⊤ : ℕ∞) (fun h => (θ,h)) a by fun_prop)

lemma Through.height_deriv_pos (p : Through b θ a) (g : Good b θ) {x : ℝ} (hx : x ∈ b.span) :
    0 < deriv (height b θ x) a := by
  unfold height
  rw [((p.graph g).variation (b.index_mem hx)).deriv]
  exact exp_pos _

lemma Through.exit_deriv_pos (p : Through b θ a) (g : Good b θ) :
    0 < deriv (exitHeight b θ) a := by
  unfold exitHeight
  rw [((p.graph g).variation one_T).deriv]
  exact exp_pos _

lemma Through.exit_smooth (p : Through b θ a) (g : Good b θ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (exitHeight b θ) a :=
  (p.graph g).smooth one_T


end I41.Circuit
