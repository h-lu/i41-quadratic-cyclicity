module

public import I41.Finite.Distortion
public import I41.Count.Proposition

@[expose] public section

/-! Fix the two windows before shrinking the coefficient neighborhood
for contraction. The closed enlarged sections retain both positive
margins required by the count. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41.Finite
open Circuit I41.Count

variable {b : Block} {h : ℝ} {θ : Params}

lemma narrow (b : Block) {P : Params → ℝ → Prop}
    (hp : ∀ᶠ k : Params × ℝ in 𝓝 (center,zΓ b.δ), P k.1 k.2) :
    ∃ k : Face b, k.big ⊆ (referenceFace b).big ∧
      ∀ᶠ θ in 𝓝 center, ∀ z ∈ k.big, P θ z := by
  rw [nhds_prod_eq] at hp
  obtain ⟨a,ha,c,hc,hac⟩ := eventually_prod_iff.mp hp
  have hi : ∀ᶠ x in 𝓝 (zΓ b.δ), x ∈ (referenceFace b).big :=
    eventually_mem_set.mpr (mem_of_superset
      (mem_interior_iff_mem_nhds.mp (referenceFace b).central)
      ((referenceFace b).core_sub.trans (Ioo_subset_Icc_self)))
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp (hc.and hi)
  have H (x : ℝ) (hx : x ∈ Icc (zΓ b.δ-r/2) (zΓ b.δ+r/2)) : c x ∧ x ∈ (referenceFace b).big := by
    apply hr'
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [hx.1,hx.2,hr]
  have hle : zΓ b.δ-r/2 ≤ zΓ b.δ+r/2 := by linarith only [hr]
  let k : Face b :=
    ⟨zΓ b.δ-r/2,zΓ b.δ-r/4,zΓ b.δ+r/4,zΓ b.δ+r/2,
      (referenceFace b).lo_pos.trans_le (H _ (left_mem_Icc.mpr hle)).2.1,
      by linarith,by linarith,by linarith,by linarith,
      lt_of_le_of_lt (H _ (right_mem_Icc.mpr hle)).2.2 (referenceFace b).hi_lt⟩
  exact ⟨k,fun _ hx => (H _ hx).2,ha.mono fun _ hθ z hz => hac hθ (H z hz).1⟩

lemma admissible {k : Windows b} (hp : k.plus.big ⊆ (referenceFace b).big)
    (hm : k.minus.big ⊆ (referenceFace b).big) : Admissible k := by
  obtain ⟨ε,he,h⟩ := sections_near b
  exact ⟨ε,he,h.mono fun _ hs =>
    ⟨fun _ hz => hs.1 _ (hp hz),fun _ hz => hs.2 _ (hm hz)⟩⟩

lemma ray_near (b : Block) :
    ∀ᶠ k : Params × ℝ in 𝓝 (center,zΓ b.δ), affine b.δ k.2 ∈ ray b := by
  have hc : ContinuousAt (fun q : Params × ℝ => b.δ*(b.δ/q.2)) (center,zΓ b.δ) := by
    fun_prop (disch := exact (zΓ_pos b.δpos.ne').ne')
  filter_upwards [hc.tendsto.eventually_const_lt (Side.high b)] with q hq
  exact ⟨hq,by simp [affine,div_eq_mul_inv]⟩

def Enter (w : Windows b) (θ : Params) (M : ℝ) :=
  ∀ h ∈ w.minus.big, Control (arrival b θ) h M ∧ deriv (arrival b θ) h < 0 ∧
    arrival b θ h ∈ (neck θ).input ∧
    Traverse (field θ) (ray b) (affine (-b.δ) h) (point θ (-rad) (arrival b θ h))

structure Marks (w : Windows b) : Prop where
  adm : Admissible w
  high : ∀ z ∈ w.plus.big, affine b.δ z ∈ ray b
  approach : ∃ M > 0, ∀ᶠ θ in 𝓝 center, Enter w θ M

lemma marks (b : Block) : ∃ w : Windows b, Marks w := by
  obtain ⟨M,hM,H⟩ := (arrival_turn b).bounded
  obtain ⟨k,hk,h₁⟩ := narrow b (P:=fun _ z => affine b.δ z ∈ ray b) (ray_near b)
  obtain ⟨l,hl,h₂⟩ := narrow b (P:=fun θ z =>
    Control (arrival b θ) z M ∧ deriv (arrival b θ) z < 0 ∧
    arrival b θ z ∈ (neck θ).input ∧
    Traverse (field θ) (ray b) (affine (-b.δ) z) (point θ (-rad) (arrival b θ z)))
    ((H.and (enters b)).mono fun _ h => ⟨h.1.1,h.1.2,h.2⟩)
  exact ⟨⟨k,l⟩,admissible hk hl,h₁.self_of_nhds,M,hM,h₂⟩

def closureMap (b : Block) (G : Transfer) (θ : Params) :=
  G θ ∘ (neck θ).exit ∘ arrival b θ

structure Complete (w : Windows b) (θ : Params) (C β : ℝ) (B : ℝ → ℝ) : Prop where
  closing : Closing w.minus.big C β B
  hits : ∀ z ∈ w.minus.big, B z ∈ interior w.plus.core
  goes : ∀ z ∈ w.minus.big,
    Traverse (field θ) (ray b) (affine (-b.δ) z) (affine b.δ (B z))

def Leave (w : Windows b) (θ : Params) (G : Transfer) (N : ℝ) :=
  ∀ x, (neck θ).Passage x →
    Control (G θ) ((neck θ).exit x) N ∧ deriv (G θ) ((neck θ).exit x) < 0 ∧
    G θ ((neck θ).exit x) ∈ interior w.plus.core ∧
    Traverse (field θ) (ray b) (point θ rad ((neck θ).exit x)) (affine b.δ (G θ ((neck θ).exit x)))

lemma leave_near (w : Windows b) :
    ∃ G : Transfer, ∃ N > 0, ∀ᶠ θ in 𝓝 center, Leave w θ G N := by
  obtain ⟨G,hG,hr⟩ := departure b
  obtain ⟨N,hN,H⟩ := hG.bounded
  have hc : ∀ᶠ q : Params × ℝ in 𝓝 (center,target), G q.1 q.2 ∈ interior w.plus.core :=
    hG.smooth.continuousAt.tendsto.eventually (eventually_mem_set.mpr
      (isOpen_interior.mem_nhds (show uncurry G (center,target) ∈ interior w.plus.core by
        rw [uncurry,hG.val];exact w.plus.central)))
  refine ⟨G,N,hN,?_⟩
  exact exit_near (P:=fun θ y => Control (G θ) y N ∧ deriv (G θ) y < 0 ∧
    G θ y ∈ interior w.plus.core ∧ Traverse (field θ) (ray b) (point θ rad y) (affine b.δ (G θ y)))
    ((H.and (hc.and hr)).mono fun _ h => ⟨h.1.1,h.1.2,h.2⟩)

variable {w : Windows b} {M N β : ℝ} {G : Transfer}

lemma complete_of_open (s : Stable θ) (hp : (neck θ).Passing)
    (ha : Enter w θ M) (he : Leave w θ G N)
    (hM : 0 < M) (hN : 0 < N)
    (hβ : ∀ x, (neck θ).Passage x → deriv (neck θ).exit x < β/(N*M)) :
    Complete w θ (2*combine N (combine constant M)) β (closureMap b G θ) := by
  let E := arrival b θ
  let L := (neck θ).exit
  let B := closureMap b G θ
  let C := combine N (combine constant M)
  have q : (neck θ).Open := ⟨s.ok,hp⟩
  have H (z : ℝ) (hz : z ∈ w.minus.big) :
      Control B z C ∧ (0 < deriv B z ∧ deriv B z ≤ β) ∧ B z ∈ interior w.plus.core ∧
      Traverse (field θ) (ray b) (affine (-b.δ) z) (affine b.δ (B z)) := by
    obtain ⟨h₁,h₁',h₀,hA⟩ := ha z hz
    have p := q.passage h₀
    have h₂ := core_control s p
    have h₂' : 0 < deriv L (E z) := p.J_pos Lower.one_T
    obtain ⟨h₃,h₃',h₄,hB⟩ := he _ p
    have hd : deriv B z = deriv (G θ) (L (E z))*(deriv L (E z)*deriv E z) := by
      exact (h₃.chain (g:=L ∘ E) (x:=z) (h₂.comp h₁)).trans (congrArg (deriv (G θ) (L (E z)) * ·) (h₂.chain h₁))
    have hpos : 0 < deriv B z := by
      rw [hd]; exact mul_pos_of_neg_of_neg h₃' (mul_neg_of_pos_of_neg h₂' h₁')
    have hu : deriv B z ≤ β := by
      rw [← abs_of_pos hpos,hd,abs_mul,abs_mul,abs_of_pos h₂']
      refine (mul_le_mul h₃.first (mul_le_mul_of_nonneg_left h₁.first h₂'.le)
        (mul_nonneg h₂'.le (abs_nonneg _)) hN.le).trans ?_
      have hv := (lt_div_iff₀ (mul_pos hN hM)).mp (hβ _ p)
      change N*(deriv (neck θ).exit (arrival b θ z)*M) ≤ β
      linarith only [hv]
    exact ⟨h₃.comp (g:=L ∘ E) (x:=z) (h₂.comp h₁),⟨hpos,hu⟩,h₄,
      (hA.trans (core_traverse s p b) (point_away θ b left_inner _)).trans hB
        (point_away θ b right_inner _)⟩
  refine ⟨⟨?_,fun z hz => (H z hz).2.1,?_⟩,fun z hz => (H z hz).2.2.1,fun z hz => (H z hz).2.2.2⟩
  · let U := {z | ContDiffAt ℝ 3 B z}
    have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun z hz =>
      (show ContDiffAt ℝ 3 B z from hz).eventually (by simp)
    exact ⟨U,ho,fun z hz => (H z hz).1.smooth,fun z hz =>
      (show ContDiffAt ℝ 3 B z from hz).contDiffWithinAt⟩
  · intro z hz
    rw [two_mul]
    exact add_le_add (H z hz).1.U (H z hz).1.V

theorem Marks.finite_passage (p : Marks w) :
    ∃ B : Transfer, ∃ C : ℝ, ∀ β > 0, ∀ᶠ θ in 𝓝 center,
      (neck θ).Passing → Complete w θ C β (B θ) := by
  obtain ⟨M,hM,hA⟩ := p.approach
  obtain ⟨G,N,hN,hG⟩ := leave_near w
  refine ⟨closureMap b G,2*combine N (combine constant M),fun β hβ => ?_⟩
  filter_upwards [stable_near,hA,hG,slope_near (div_pos hβ (mul_pos hN hM))] with θ s ha he h
  exact fun hp => complete_of_open s hp ha he hM hN h

end I41.Finite
