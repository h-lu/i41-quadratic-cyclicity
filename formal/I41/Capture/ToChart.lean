module

public import I41.Capture.FirstExit

@[expose] public section

/-! Convert a physical-time trajectory in the high strip into a genuine
through input of the polynomial chart. The clock is strictly increasing
and finite on the given closed segment. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41.Capture
open Circuit I41.Finite

def V (p : Plane) := p.1/p.2
def Z (p : Plane) := 1/p.2

lemma chart_affine {v z : ℝ} (hz : 0 < z) : V (affine v z) = v ∧ Z (affine v z) = z := by
  simp only [V,Z,affine]
  constructor <;> field_simp

lemma affine_chart {p : Plane} (hp : 0 < p.2) : affine (V p) (Z p) = p := by
  apply Prod.ext <;> simp only [affine,V,Z] <;> field_simp

variable {b : Block} {θ : Params} {γ : ℝ → Plane} {t L h : ℝ} {p : Plane}

lemma V_d (H : Solves (field θ) γ) (hp : 0 < (γ t).2) :
    HasDerivAt (fun u => V (γ u)) (-(γ t).2*D θ (V (γ t)) (Z (γ t))) t := by
  have he := (raw_eval θ (V (γ t)) (Z (γ t)) (one_div_pos.mpr hp).ne').1
  rw [affine_chart hp] at he
  refine ((H.fst t).div (H.snd t) hp.ne').congr_deriv ?_
  rw [neg_mul,← mul_neg]
  rw [he]
  unfold V Z
  field_simp

lemma Z_d (H : Solves (field θ) γ) (hp : 0 < (γ t).2) :
    HasDerivAt (fun u => Z (γ u))
      ((γ t).2*(-Z (γ t)*G θ (V (γ t)) (Z (γ t)))) t := by
  have he := (raw_eval θ (V (γ t)) (Z (γ t)) (one_div_pos.mpr hp).ne').2
  rw [affine_chart hp] at he
  refine ((hasDerivAt_const t (1:ℝ)).div (H.snd t) hp.ne').congr_deriv ?_
  rw [he]
  unfold Z
  field_simp;ring

structure Physical (b : Block) (θ : Params) (h L : ℝ) (γ : ℝ → Plane) : Prop where
  sol : Solves (field θ) γ
  start : γ 0 = affine b.δ h
  pos : 0 < L
  height : h ∈ Ioc 0 b.top
  strip : ∀ t ∈ Icc 0 L, V (γ t) ∈ b.span ∧ 1 ≤ (2*b.top)*(γ t).2
  finish : V (γ L) = -b.δ

namespace Physical
lemma high (q : Physical b θ h L γ) (ht : t ∈ Icc 0 L) : 0 < (γ t).2 :=
  pos_of_mul_pos_right (zero_lt_one.trans_le (q.strip _ ht).2) (mul_pos two_pos b.top_pos).le

lemma box (q : Physical b θ h L γ) (ht : t ∈ Icc 0 L) : (V (γ t),Z (γ t)) ∈ b.box :=
  ⟨(q.strip _ ht).1,(one_div_pos.mpr (q.high ht)).le,(div_le_iff₀ (q.high ht)).mpr (q.strip _ ht).2⟩

lemma clock (q : Physical b θ h L γ) :
    ∃ r > 0, ∃ j : ℝ → ℝ, j 0 = 0 ∧ j r = L ∧ MapsTo j (Icc 0 r) (Icc 0 L) ∧
      ∀ t ∈ Icc 0 r, HasDerivAt j (1/(γ (j t)).2) t := by
  have sub : MapsTo (fun u => L*u) Lower.T (Icc 0 L) := by
    intro u hu
    exact ⟨mul_nonneg q.pos.le hu.1,mul_le_of_le_one_right q.pos.le hu.2⟩
  let τ := fun u => L*(γ (L*u)).2
  have hc : ContinuousOn τ Lower.T := by
    have h := q.sol.cont
    unfold τ;fun_prop
  have hp (u) (hu : u ∈ Lower.T) : 0 < τ u := mul_pos q.pos (q.high (sub hu))
  obtain ⟨φ,h₀,hd⟩ := Lower.clock_exists hc hp
  have h₁ : 0 < φ 1 := by rw [← h₀];exact φ.strictMono zero_lt_one
  have hi : φ.symm 0 = 0 := by simpa only [h₀] using φ.symm_apply_apply 0
  have hm : MapsTo φ.symm (Icc 0 (φ 1)) Lower.T := by
    intro t ht
    exact ⟨by simpa only [hi] using φ.symm.monotone ht.1,by simpa using φ.symm.monotone ht.2⟩
  refine ⟨φ 1,h₁,fun t => L*φ.symm t,by simp [hi],by simp,fun _ ht => sub (hm ht),?_⟩
  intro t ht
  have he : (⇑φ ∘ ⇑φ.symm) =ᶠ[𝓝 t] (fun x => x) := Eventually.of_forall φ.apply_symm_apply
  have h := HasDerivAt.of_comp_left φ.symm.continuous.continuousAt
    (hd _ (hm ht)) (hasDerivAt_id' t) (hp _ (hm ht)).ne' he
  refine (h.const_mul L).congr_deriv ?_
  unfold τ
  have := q.pos
  have := q.high (sub (hm ht))
  field_simp

theorem through (q : Physical b θ h L γ) :
    ∃ r v z, Passage b θ h r v z ∧ z r = Z (γ L) := by
  obtain ⟨r,hr,j,h₀,h₁,hm,hj⟩ := q.clock
  refine ⟨r,fun t => V (γ (j t)),fun t => Z (γ (j t)),⟨hr,?_,?_,?_,fun _ ht => q.box (hm ht),?_,?_⟩,
    by simp only [h₁]⟩
  · rw [h₀,q.start]; exact (chart_affine q.height.1).1
  · rw [h₀,q.start]; exact (chart_affine q.height.1).2
  · rw [h₁,q.finish]
  · intro t ht
    have hp := q.high (hm ht)
    refine (((V_d q.sol hp).comp t (hj t ht)).congr_deriv ?_).hasDerivWithinAt
    field_simp
  · intro t ht
    have hp := q.high (hm ht)
    refine (((Z_d q.sol hp).comp t (hj t ht)).congr_deriv ?_).hasDerivWithinAt
    field_simp

end Physical

end I41.Capture
