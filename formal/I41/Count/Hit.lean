module

public import I41.Count.Fraction

@[expose] public section

/-! First contact with z = level * t². -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
set_option maxRecDepth 4096

lemma first_crossing {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (ha : f a < g a) (hb : g b ≤ f b) :
    ∃ x ∈ Icc a b, f x = g x ∧ ∀ t ∈ Icc a x, f t ≤ g t := by
  have H (t : ℝ) (ht : t ∈ Icc a b) (h : g t ≤ f t) :
      ∃ z ∈ Icc a t, f z = g z := by
    obtain ⟨z,hz,he⟩ := intermediate_value_Icc ht.1
      ((hf.sub hg).mono (Icc_subset_Icc le_rfl ht.2))
      (show 0 ∈ Icc ((f-g) a) ((f-g) t) from ⟨sub_nonpos.mpr ha.le,sub_nonneg.mpr h⟩)
    exact ⟨z,hz,sub_eq_zero.mp he⟩
  obtain ⟨z,hz,he⟩ := H b (right_mem_Icc.mpr hab) hb
  have hs := isCompact_Icc.of_isClosed_subset
    ((isClosed_Icc.isClosed_le hf hg).inter (isClosed_Icc.isClosed_le hg hf))
    (fun _ hx => hx.1.1)
  obtain ⟨x,⟨⟨hx,hx'⟩,⟨_,hx''⟩⟩,hmin⟩ :=
    hs.exists_isLeast ⟨z,⟨hz,he.le⟩,hz,he.ge⟩
  refine ⟨x,hx,le_antisymm hx' hx'',?_⟩
  intro t ht
  rcases eq_or_lt_of_le ht.2 with h|h
  · exact h.symm ▸ hx'
  · by_contra! hn
    obtain ⟨s,hs,he⟩ := H t ⟨ht.1,h.le.trans hx.2⟩ hn.le
    have hs' : s ∈ Icc a b := ⟨hs.1,(hs.2.trans h.le).trans hx.2⟩
    exact (lt_of_le_of_lt hs.2 h).not_ge (hmin ⟨⟨hs',he.le⟩,hs',he.ge⟩)

namespace Run
variable {u : Run} {m y t x : ℝ}

structure Hit (u : Run) (m y x : ℝ) : Prop extends u.Layer m y where
  lower : reachFactor*m ≤ x
  upper : x ≤ y
  contact : u.z x = level*x^2
  before : ∀ t ∈ Icc (20*m) x, u.z t ≤ level*t^2

lemma Layer.hit (p : u.Layer m y) (hz : level*y^2 ≤ u.z y) :
    ∃ x, u.Hit m y x := by
  have he (t : ℝ) (ht : t ∈ Icc (20*m) y) (hc : t ≤ reachFactor*m) :
      u.z t < level*t^2 := by
    have h := p.z_early (subspan p.middle p.mem ht) hc
    have ht' : m ≤ t := by linarith only [ht.1,p.mpos]
    linarith only [h,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.mpos.le ht' 2) level_pos.le,
      mul_pos level_pos (sq_pos_of_pos p.mpos)]
  have h₀ := he _ (left_mem_Icc.mpr p.mid)
    (mul_le_mul_of_nonneg_right large_reachFactor p.mpos.le)
  obtain ⟨x,hx,hz,h⟩ := first_crossing (g:=fun t => level*t^2) p.mid
    (p.zcont.mono (subspan p.middle p.mem)) (by fun_prop) h₀ hz
  exact ⟨x,p,le_of_not_gt (fun hn => (he x hx hn.le).ne hz),hx.2,hz,h⟩

namespace Hit

lemma middle_le (p : u.Hit m y x) : 20*m ≤ x :=
  (mul_le_mul_of_nonneg_right large_reachFactor p.mpos.le).trans p.lower
lemma m_le (p : u.Hit m y x) : m ≤ x := by linarith only [p.middle_le,p.mpos]
lemma pos (p : u.Hit m y x) : 0 < x := p.mpos.trans_le p.m_le
lemma at_hit (p : u.Hit m y x) : x ∈ u.s.I := ⟨p.pos.le,p.upper.trans p.mem.2⟩
lemma at_y (p : u.Hit m y x) : x ∈ Icc 0 y := ⟨p.pos.le,p.upper⟩
lemma in_mid (p : u.Hit m y x) (ht : t ∈ Icc (20*m) x) : t ∈ Icc 0 y :=
  ⟨p.middle.1.trans ht.1,ht.2.trans p.upper⟩
lemma in_span (p : u.Hit m y x) (ht : t ∈ Icc (20*m) x) : t ∈ u.s.I :=
  subspan p.middle p.at_hit ht

lemma D_small (p : u.Hit m y x) (ht : t ∈ Icc (20*m) x) : u.D t ≤ t^2/100 := by
  unfold D Arm.den
  have h := p.before _ ht
  unfold level at h
  linarith only [h,(abs_le.mp (p.A_middle (p.in_span ht) ht.1)).2,sq_nonneg t]

lemma D_hit (p : u.Hit m y x) : level*x^2/2 ≤ u.D x := by
  unfold D Arm.den
  rw [p.contact]
  unfold level
  linarith only [(abs_le.mp (p.A_late p.at_hit p.lower)).1,sq_nonneg x]

lemma V_hit (p : u.Hit m y x) : u.V x ≤ 1/10^57*x^2 := by
  have h₁ := (abs_le.mp (p.V_close p.at_y)).2
  rw [p.contact] at h₁
  unfold level at h₁
  linarith only [h₁,(abs_le.mp (p.A_late p.at_hit p.lower)).2,
    mul_le_mul_of_nonneg_right p.small (sq_nonneg x),sq_nonneg x]

lemma J_hit (p : u.Hit m y x) : u.J x ≤ 1/10^35 := by
  have h := mul_le_mul_of_nonneg_right p.D_hit (p.Jpos _ p.at_hit).le
  unfold level at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos p.pos)
  have H := p.V_hit
  unfold V at H
  linarith only [h,H,sq_nonneg x]

lemma F_hit (p : u.Hit m y x) : 1/2 ≤ u.F x := by
  unfold F;linarith only [p.J_hit]

end Hit
end Run

end I41.Count
