module

public import I41.Circuit.Turning

@[expose] public section

/-! Exact reparametrization in both directions. A strictly regular scalar
solution is returned to an actual trajectory with a positive finite clock. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Circuit
open Lower

lemma equal_on_unit {u v w : ℝ → ℝ} (h : u 0 = v 0)
    (hu : ∀ t ∈ T, HasDerivWithinAt u (w t) T t)
    (hv : ∀ t ∈ T, HasDerivWithinAt v (w t) T t) : EqOn u v T := by
  have hd := uniqueDiffOn_Icc (zero_lt_one : (0:ℝ) < 1)
  apply (convex_Icc _ _).eqOn_of_fderivWithin_eq
    (fun t ht => (hu t ht).differentiableWithinAt)
    (fun t ht => (hv t ht).differentiableWithinAt) hd _ zero_T h
  intro t ht
  rw [((hu t ht).hasFDerivWithinAt.fderivWithin (hd t ht)),
      ((hv t ht).hasFDerivWithinAt.fderivWithin (hd t ht))]

lemma unit_clock {u τ : ℝ → ℝ} (h : u 0 = 0) (hc : ContinuousOn τ T)
    (hp : ∀ t ∈ T, 0 < τ t) (hd : ∀ t ∈ T, HasDerivWithinAt u (τ t) T t) :
    ∃ φ : ℝ ≃o ℝ, EqOn φ u T ∧ ∀ t ∈ T, HasDerivAt φ (τ t) t := by
  obtain ⟨φ,h0,hφ⟩ := clock_exists hc hp
  exact ⟨φ,equal_on_unit (h0.trans h.symm) (fun t ht => (hφ t ht).hasDerivWithinAt) hd,hφ⟩

lemma inverse_clock {φ : ℝ ≃o ℝ} {τ : ℝ → ℝ}
    (hp : ∀ t ∈ T, 0 < τ t) (hd : ∀ t ∈ T, HasDerivAt φ (τ t) t)
    {s : ℝ} (hs : φ.symm s ∈ T) :
    HasDerivAt φ.symm (1/τ (φ.symm s)) s :=
  HasDerivAt.of_comp_left φ.symm.continuous.continuousAt (hd _ hs)
    (hasDerivAt_id' s) (hp _ hs).ne' (Eventually.of_forall φ.apply_symm_apply)

namespace Block
variable (b : Block)
def x (t : ℝ) := b.δ-2*b.δ*t
def index (v : ℝ) := (b.δ-v)/(2*b.δ)
@[simp] lemma x_zero : b.x 0 = b.δ := by simp [x]
@[simp] lemma x_one : b.x 1 = -b.δ := by unfold x; ring
@[simp] lemma index_right : b.index b.δ = 0 := by simp [index]
@[simp] lemma index_left : b.index (-b.δ) = 1 := by
  have := b.δpos
  unfold index
  field_simp
  ring
@[simp] lemma x_index (v : ℝ) : b.x (b.index v) = v := by
  have := b.δpos
  unfold x index
  field_simp
  ring
@[simp] lemma index_x (t : ℝ) : b.index (b.x t) = t := by
  have := b.δpos
  unfold x index
  field_simp
  ring
lemma x_mem {t : ℝ} (ht : t ∈ T) : b.x t ∈ b.span := by
  unfold x
  constructor <;> nlinarith [b.δpos,ht.1,ht.2]
lemma index_mem {v : ℝ} (hv : v ∈ b.span) : b.index v ∈ T := by
  have := b.δpos
  unfold index
  exact ⟨div_nonneg (sub_nonneg.mpr hv.2) (by positivity),
    (div_le_iff₀ (by positivity : 0 < 2*b.δ)).mpr (by linarith [hv.1])⟩
lemma x_deriv (t : ℝ) : HasDerivAt b.x (-(2*b.δ)) t :=
  (((hasDerivAt_id' t).const_mul (2*b.δ)).const_sub b.δ).congr_deriv (by ring)
end Block

def velocity (b : Block) (θ : Params) (t z : ℝ) :=
  -(2*b.δ)*z*G θ (b.x t) z / D θ (b.x t) z

structure Graph (b : Block) (θ : Params) (h : ℝ) (u : ℝ → ℝ) : Prop
    extends Sol (velocity b θ) h u where
  positive : ∀ t ∈ T, 0 < u t
  speed : ∀ t ∈ T, 0 < D θ (b.x t) (u t)

variable {b : Block} {θ : Params} {h L : ℝ} {v z u : ℝ → ℝ}

lemma velocity_nice {t y : ℝ} (hy : 0 < D θ (b.x t) y) : Nice (velocity b θ) (t,y) := by
  unfold Nice uncurry velocity
  refine ContDiffAt.div ?_ ?_ hy.ne'
  · unfold G R S Block.x; fun_prop
  · unfold D M ell Block.x; fun_prop

lemma Graph.regular (p : Graph b θ h u) : RegularSol (velocity b θ) h u :=
  ⟨p.toSol,fun t ht => velocity_nice (p.speed t ht)⟩

lemma Passage.as_graph (p : Passage b θ h L v z) (g : Good b θ) (hh : 0 < h) :
    ∃ u, Graph b θ h u ∧ ∀ t ∈ Icc 0 L, u (b.index (v t)) = z t := by
  let d := fun t => L*t
  have hd : MapsTo d T (Icc 0 L) := by
    intro t ht
    unfold d
    constructor <;> nlinarith [ht.1,ht.2,p.time]
  have hd' (t : ℝ) : HasDerivAt d L t :=
    ((hasDerivAt_id' t).const_mul L).congr_deriv (mul_one _)
  let τ := fun t => D θ (v (d t)) (z (d t))*L/(2*b.δ)
  have hc : ContinuousOn τ T :=
    ((p.D_cont.comp (show ContinuousOn d T from fun _ _ =>
      (hd' _).continuousAt.continuousWithinAt) hd).mul continuousOn_const).div_const _
  have hp : ∀ t ∈ T, 0 < τ t := fun _ ht => div_pos
    (mul_pos (p.D_pos g hh (hd ht)) p.time) (mul_pos (by norm_num) b.δpos)
  have hw : ∀ t ∈ T, HasDerivWithinAt (fun s => b.index (v (d s))) (τ t) T t := by
    intro t ht
    have hv := (p.horizontal _ (hd ht)).comp t (hd' t).hasDerivWithinAt hd
    exact ((hv.const_sub b.δ).div_const (2*b.δ)).congr_deriv (by dsimp [τ]; ring)
  obtain ⟨φ,he,hφ⟩ := unit_clock (by simp [d,p.start]) hc hp hw
  have he₀ : φ 0 = 0 := by simpa [d,p.start] using he zero_T
  have he₁ : φ 1 = 1 := by simpa [d,p.finish] using he one_T
  have hi₀ : φ.symm 0 = 0 := by simpa [he₀] using φ.symm_apply_apply 0
  have hi₁ : φ.symm 1 = 1 := by simpa [he₁] using φ.symm_apply_apply 1
  have hm : MapsTo φ.symm T T := fun _ ht =>
    ⟨by simpa only [hi₀] using φ.symm.monotone ht.1,by simpa only [hi₁] using φ.symm.monotone ht.2⟩
  let e := d ∘ φ.symm
  have hs : MapsTo e T (Icc 0 L) := hd.comp hm
  have hx (t : ℝ) (ht : t ∈ T) : b.x t = v (e t) := by
    have hi := he (hm ht)
    rw [φ.apply_symm_apply] at hi
    exact (congrArg b.x hi).trans (b.x_index _)
  refine ⟨z ∘ e,⟨⟨by simp [e,d,hi₀,p.init],?_⟩,fun _ ht => p.z_pos hh (hs ht),?_⟩,?_⟩
  · intro t ht
    have hψ := (hd' _).comp t (inverse_clock hp hφ (hm ht))
    refine ((p.vertical _ (hs ht)).comp t hψ.hasDerivWithinAt hs).congr_deriv ?_
    have hn := (p.D_pos g hh (hs ht)).ne'
    have hl := p.time.ne'
    have hb := b.δpos.ne'
    rw [velocity,hx t ht]
    change -z (e t)*G θ (v (e t)) (z (e t))*
      (L*(1/(D θ (v (e t)) (z (e t))*L/(2*b.δ)))) = _
    simp only [comp_apply]
    field_simp
  · intro t ht
    rw [hx t ht]
    exact p.D_pos g hh (hs ht)
  · intro t ht
    have hl := p.time
    have htm : t/L ∈ T := ⟨div_nonneg ht.1 hl.le,(div_le_one hl).mpr ht.2⟩
    have hdv : d (t/L) = t := mul_div_cancel₀ _ hl.ne'
    have hi := he htm
    simp only [hdv] at hi
    simp only [← hi,e,comp_apply,φ.symm_apply_apply,hdv]



lemma Graph.as_passage (p : Graph b θ h u) (hub : ∀ t ∈ T, u t ≤ 2*b.top) :
    ∃ L v z, Passage b θ h L v z ∧ z L = u 1 := by
  let τ := fun t => 2*b.δ / D θ (b.x t) (u t)
  have hp : ∀ t ∈ T, 0 < τ t := fun _ ht =>
    div_pos (mul_pos (by norm_num) b.δpos) (p.speed _ ht)
  have hc : ContinuousOn τ T := by
    have := p.cont
    have hD : ContinuousOn (fun t => D θ (b.x t) (u t)) T := by
      unfold D M ell Block.x
      fun_prop
    exact continuousOn_const.div hD (fun t ht => (p.speed t ht).ne')
  obtain ⟨φ,h₀,hφ⟩ := clock_exists hc hp
  have h₁ : 0 < φ 1 := by rw [← h₀]; exact φ.strictMono zero_lt_one
  have hi₀ : φ.symm 0 = 0 := by simpa only [h₀] using φ.symm_apply_apply 0
  have hm : MapsTo φ.symm (Icc 0 (φ 1)) T := fun _ ht =>
    ⟨by simpa only [hi₀] using φ.symm.monotone ht.1,by simpa using φ.symm.monotone ht.2⟩
  refine ⟨φ 1,b.x ∘ φ.symm,u ∘ φ.symm,⟨h₁,by simp [hi₀],by simp [hi₀,p.init],
    by simp,fun t ht => ⟨b.x_mem (hm ht),(p.positive _ (hm ht)).le,hub _ (hm ht)⟩,
    ?_,?_⟩,by simp⟩
  · intro t ht
    refine ((b.x_deriv _).comp t (inverse_clock hp hφ (hm ht))).hasDerivWithinAt.congr_deriv ?_
    have := b.δpos
    simp only [comp_apply,τ]
    field_simp
  · intro t ht
    have hi := inverse_clock hp hφ (hm ht)
    refine ((p.ode _ (hm ht)).comp t hi.hasDerivWithinAt hm).congr_deriv ?_
    have := b.δpos
    have := p.speed _ (hm ht)
    simp only [comp_apply,τ,velocity]
    field_simp

def path (b : Block) (θ : Params) (h : ℝ) := solve (velocity b θ) h
def height (b : Block) (θ : Params) (v h : ℝ) := path b θ h (b.index v)
def exitHeight (b : Block) (θ : Params) (h : ℝ) := path b θ h 1

lemma Graph.path_eq (p : Graph b θ h u) : EqOn (path b θ h) u T := p.regular.solve_eq

lemma Graph.canonical (p : Graph b θ h u) : Graph b θ h (path b θ h) := by
  refine ⟨(solve_spec ⟨u,p.regular⟩).toSol,?_,?_⟩
  · intro t ht
    rw [p.path_eq ht]
    exact p.positive _ ht
  · intro t ht
    rw [p.path_eq ht]
    exact p.speed _ ht

lemma Through.graph (p : Through b θ h) (g : Good b θ) : Graph b θ h (path b θ h) := by
  obtain ⟨hh,L,v,z,q⟩ := p
  obtain ⟨_,hu,_⟩ := q.as_graph g hh.1
  exact hu.canonical

lemma Passage.height_eq (p : Passage b θ h L v z) (g : Good b θ) (hh : 0 < h)
    {t : ℝ} (ht : t ∈ Icc 0 L) : height b θ (v t) h = z t := by
  obtain ⟨u,hu,he⟩ := p.as_graph g hh
  exact (hu.path_eq (b.index_mem (p.inside t ht).1)).trans (he t ht)

lemma Passage.exit_eq (p : Passage b θ h L v z) (g : Good b θ) (hh : 0 < h) :
    exitHeight b θ h = z L := by
  simpa [p.finish,height,exitHeight] using p.height_eq g hh (right_mem_Icc.mpr p.time.le)

lemma Through.scalar (p : Through b θ h) (g : Good b θ) {v : ℝ} (hv : v ∈ b.span) :
    HasDerivWithinAt (fun w => height b θ w h)
      (height b θ v h * G θ v (height b θ v h) / D θ v (height b θ v h)) b.span v := by
  have hi : HasDerivAt b.index (-1/(2*b.δ)) v :=
    ((hasDerivAt_id' v).const_sub b.δ).div_const (2*b.δ)
  refine (((p.graph g).ode _ (b.index_mem hv)).comp v hi.hasDerivWithinAt
    (fun _ ht => b.index_mem ht)).congr_deriv ?_
  rw [velocity,b.x_index]
  have := b.δpos
  unfold height
  field_simp


end I41.Circuit
