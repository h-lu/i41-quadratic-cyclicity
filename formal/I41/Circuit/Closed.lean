module

public import I41.Circuit.Physical
public import I41.Circuit.Interval

@[expose] public section

/-! The closed block in Definition 2.1 has the top trajectory as
upper boundary. Its passage predicate agrees with the initially
more permissive one in the closed rectangle. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Circuit
open Lower

def roof (b : Block) (θ : Params) (x : ℝ) := height b θ x b.top
def closedBlock (b : Block) (θ : Params) : Set Plane :=
  {p | p.1 ∈ b.span ∧ p.2 ∈ Icc 0 (roof b θ p.1)}

def ClosedThrough (b : Block) (θ : Params) (h : ℝ) : Prop :=
  h ∈ Ioc 0 b.top ∧ ∃ L > 0, ∃ u : ℝ → Plane, u 0 = (b.δ,h) ∧ (u L).1 = -b.δ ∧
    MapsTo u (Icc 0 L) (closedBlock b θ) ∧
    ∀ t ∈ Icc 0 L, HasDerivWithinAt u (raw θ (u t)) (Icc 0 L) t

variable {b : Block} {θ : Params} {h L : ℝ} {v z : ℝ → ℝ}

lemma roof_band (g : Good b θ) {x : ℝ} (hx : x ∈ b.span) :
    b.top/2 < roof b θ x ∧ roof b θ x < 2*b.top := by
  obtain ⟨u,p,h⟩ := upper_graph g
  have ht := b.index_mem hx
  have hh := h _ ht
  rw [Real.dist_eq,abs_lt] at hh
  rw [roof,height,p.path_eq ht]
  constructor <;> linarith only [hh,b.top_pos]

lemma roof_cont (g : Good b θ) : ContinuousOn (roof b θ) b.span :=
  ((top_through g).graph g).cont.comp
    (show Continuous b.index by unfold Block.index;fun_prop).continuousOn
    (fun _ hx => b.index_mem hx)

lemma closedBlock_sub (g : Good b θ) : closedBlock b θ ⊆ b.box :=
  fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.trans (roof_band g hp.1).2.le⟩

lemma closedBlock_compact (g : Good b θ) : IsCompact (closedBlock b θ) := by
  have hc : ContinuousOn (fun p : Plane => roof b θ p.1) b.box :=
    (roof_cont g).comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have he : closedBlock b θ = {p ∈ b.box | p.2 ≤ roof b θ p.1} :=
    Subset.antisymm (fun _ hp => ⟨closedBlock_sub g hp,hp.2.2⟩)
      fun _ hp => ⟨hp.1.1,hp.1.2.1,hp.2⟩
  rw [he]
  exact b.box_compact.of_isClosed_subset
    (b.box_compact.isClosed.isClosed_le continuous_snd.continuousOn hc) (fun _ hp => hp.1)

lemma Passage.below_roof (p : Passage b θ h L v z) (g : Good b θ) (hh : h ∈ Ioc 0 b.top)
    {t : ℝ} (ht : t ∈ Icc 0 L) :
    0 < z t ∧ z t ≤ roof b θ (v t) := by
  have hv := (p.inside _ ht).1
  have ha : Through b θ h := ⟨hh,_,_,_,p⟩
  rw [← p.height_eq g hh.1 ht]
  exact ⟨(ha.graph g).positive _ (b.index_mem hv),
    (height_strict g hv).monotoneOn ha (top_through g) hh.2⟩

lemma through_closed_iff (g : Good b θ) : Through b θ h ↔ ClosedThrough b θ h := by
  constructor
  · rintro ⟨hh,L,v,z,p⟩
    refine ⟨hh,L,p.time,fun t => (v t,z t),Prod.ext p.start p.init,p.finish,?_,?_⟩
    · intro t ht
      have h₁ := p.below_roof g hh ht
      exact ⟨(p.inside t ht).1,h₁.1.le,h₁.2⟩
    · exact fun t ht => (p.horizontal t ht).prodMk (p.vertical t ht)
  · rintro ⟨hh,L,hL,u,h₀,h₁,hb,hu⟩
    exact ⟨hh,L,fun t => (u t).1,fun t => (u t).2,hL,
      congrArg Prod.fst h₀,congrArg Prod.snd h₀,h₁,
      fun _ ht => closedBlock_sub g (hb ht),fun t ht => (hu t ht).fst,
      fun t ht => (hu t ht).snd⟩

theorem closed_inputs (b : Block) :
    ∀ᶠ θ in 𝓝 center, IsCompact (closedBlock b θ) ∧
      (∀ x ∈ b.span, b.top/2 < roof b θ x ∧ roof b θ x < 2*b.top) ∧
      {h | ClosedThrough b θ h} = Ioc (threshold b θ) b.top := by
  filter_upwards [good_near b] with θ g
  refine ⟨closedBlock_compact g,fun _ hx => roof_band g hx,?_⟩
  rw [← through_interval g]
  exact Set.ext fun _ => (through_closed_iff g).symm

end I41.Circuit
