module

public import I41.Count.Error

@[expose] public section

/-! The central scale m² = a in the remaining regime. All numerical
constants here are independent of the two windows and the closing map. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
set_option maxRecDepth 4096

def reachFactor : ℝ := 10^30
def level : ℝ := 1/10^20
def seed : ℝ := level/2 * exp (-(2+2*reachFactor^2))

lemma large_reachFactor : 20 ≤ reachFactor := by norm_num [reachFactor]
lemma reachFactor_pos : 0 < reachFactor := lt_of_lt_of_le (by norm_num) large_reachFactor
lemma level_pos : 0 < level := by unfold level;positivity
lemma seed_pos : 0 < seed := mul_pos (half_pos level_pos) (exp_pos _)
lemma seed_small : seed ≤ 1 := by
  have h : exp (-(2+2*reachFactor^2)) ≤ 1 :=
    exp_le_one_iff.mpr (by nlinarith [sq_nonneg reachFactor])
  unfold seed
  exact (mul_le_mul_of_nonneg_left h (half_pos level_pos).le).trans (by norm_num [level])

namespace Run
variable {u : Run} {m y t : ℝ}

structure Layer (u : Run) (m y : ℝ) : Prop extends u.Valid where
  mpos : 0 < m
  mem : y ∈ u.s.I
  width : reachFactor*m ≤ y
  scale : u.s.a = m^2
  pole : 0 ≤ u.s.d
  small_d : u.s.d ≤ y*m
  small_b : |u.s.b| ≤ y
  start : u.z 0 ≤ seed*m^2
  normalized : u.fraction 0*(1-u.s.b) = 1
  initialU : u.U 0 = 0
  initialB : u.B 0 = 0

namespace Layer

lemma mid (p : u.Layer m y) : 20*m ≤ y :=
  (mul_le_mul_of_nonneg_right large_reachFactor p.mpos.le).trans p.width
lemma core (p : u.Layer m y) : m ≤ y := by linarith only [p.mid,p.mpos]
lemma ypos (p : u.Layer m y) : 0 < y := p.mpos.trans_le p.core
lemma central (p : u.Layer m y) : m ∈ u.s.I := ⟨p.mpos.le,p.core.trans p.mem.2⟩
lemma middle (p : u.Layer m y) : 20*m ∈ u.s.I :=
  ⟨mul_nonneg (by norm_num) p.mpos.le,p.mid.trans p.mem.2⟩
lemma short (p : u.Layer m y) (ht : t ∈ u.s.I) : t ≤ 1/10^90 :=
  ht.2.trans (p.ok.short.trans (by norm_num [tiny]))
lemma small (p : u.Layer m y) : y ≤ 1/10^90 := p.short p.mem
lemma inner (p : u.Layer m y) (ht : t ∈ Icc 0 y) : t ∈ u.s.I := subspan p.zero p.mem ht

lemma A_early (p : u.Layer m y) (ht : t ∈ u.s.I) (h : t ≤ reachFactor*m) :
    |u.s.A t-m^2| ≤ m^2/2 := by
  have H := p.ok.difference p.pole ht
  rw [p.scale,abs_of_nonneg (sq_nonneg m)] at H
  have h₁ := mul_le_mul (p.small_d.trans
    (mul_le_mul_of_nonneg_right p.small p.mpos.le)) h ht.1
    (show 0 ≤ 1/10^90*m by have := p.mpos;positivity)
  have h₂ := mul_le_mul (p.small_b.trans p.small) (pow_le_pow_left₀ ht.1 h 2)
    (sq_nonneg _) (by norm_num)
  have h₃ := mul_le_mul (p.short ht) (pow_le_pow_left₀ ht.1 h 2) (sq_nonneg _) (by norm_num)
  unfold reachFactor at h₁ h₂ h₃
  linarith only [H,h₁,h₂,h₃,sq_nonneg m,mul_le_mul_of_nonneg_left (p.short ht) (sq_nonneg m)]

lemma D_early (p : u.Layer m y) (ht : t ∈ u.s.I) (h : t ≤ reachFactor*m) :
    m^2/2 ≤ u.D t := by
  unfold D Arm.den
  linarith only [(abs_le.mp (p.A_early ht h)).1,p.zpos ht]

lemma A_late (p : u.Layer m y) (ht : t ∈ u.s.I) (h : reachFactor*m ≤ t) :
    |u.s.A t| ≤ 1/10^58*t^2 := by
  have H := p.ok.A_abs p.pole ht
  rw [p.scale,abs_of_nonneg (sq_nonneg m)] at H
  have h₁ : u.s.d ≤ 1/10^90*t := by
    have h' : m ≤ t := by linarith only [h,p.mpos,mul_le_mul_of_nonneg_right large_reachFactor p.mpos.le]
    exact p.small_d.trans (mul_le_mul p.small h' p.mpos.le (by norm_num))
  have h₂ := pow_le_pow_left₀ (mul_nonneg reachFactor_pos.le p.mpos.le) h 2
  unfold reachFactor at h₂
  linarith only [H,h₂,mul_le_mul_of_nonneg_right h₁ ht.1,sq_nonneg t,
    mul_le_mul_of_nonneg_right (p.small_b.trans p.small) (sq_nonneg t),
    mul_le_mul_of_nonneg_right (p.short ht) (sq_nonneg t)]

lemma A_middle (p : u.Layer m y) (ht : t ∈ u.s.I) (h : 20*m ≤ t) :
    |u.s.A t| ≤ t^2/200 := by
  rcases le_total t (reachFactor*m) with h'|h'
  · have H := abs_le.mp (p.A_early ht h')
    have h₁ := pow_le_pow_left₀ (mul_nonneg (by norm_num) p.mpos.le) h 2
    apply abs_le.mpr
    constructor <;> linarith only [H.1,H.2,h₁,sq_nonneg m]
  · linarith only [p.A_late ht h',sq_nonneg t]

end Layer
end Run

namespace Run.Layer
variable {u : Run} {m y t x : ℝ}

lemma z_early (p : u.Layer m y) (hx : x ∈ u.s.I) (h : x ≤ reachFactor*m) :
    u.z x ≤ level/2*m^2 := by
  let E (t : ℝ) := -(2*t+2*t^2/m^2)
  have hm := p.mpos
  have hE (t : ℝ) : HasDerivAt E (-(2+4*t/m^2)) t := by
    have H := hasDerivAt_id' t
    refine (((H.const_mul 2).add (((H.pow 2).const_mul 2).div_const (m^2))).neg).congr_deriv ?_
    ring
  have hc : ContinuousOn (fun t => exp (E t)) u.s.I :=
    fun t _ => (hE t).exp.continuousAt.continuousWithinAt
  have H : - (exp (E 0)*u.z 0) ≤ -(exp (E x)*u.z x) := by
    refine growth (a:=0) (b:=x) (f:=fun t => -(exp (E t)*u.z t)) hx.1 ((hc.mul p.zcont).neg.mono (subspan p.zero hx)) ?_
    intro t ht
    have hi := inside p.zero hx ht
    have hs := interior_subset hi
    refine ⟨_,(((hE t).exp.mul (p.z' hi)).neg),neg_nonneg.mpr ?_⟩
    have hf : u.s.f t/u.D t ≤ 4*t/m^2 := by
      rw [div_le_div_iff₀ (p.Dpos hs) (sq_pos_of_pos hm)]
      linarith only [mul_le_mul_of_nonneg_right (p.ok.f_bounds hs).2 (sq_nonneg m),
        mul_le_mul_of_nonneg_left (p.D_early hs (ht.2.le.trans h)) ht.1.le,
        mul_pos ht.1 (sq_pos_of_pos hm)]
    have h₁ := mul_le_mul_of_nonneg_right (add_le_add (abs_lt.mp (p.ok.k_bound t hs)).2.le hf)
      (mul_pos (exp_pos (E t)) (p.zpos hs)).le
    rw [mul_div_right_comm (u.s.f t)]
    linarith only [h₁]
  have hu : -(2+2*reachFactor^2) ≤ E x := by
    have H := pow_le_pow_left₀ hx.1 h 2
    have hu : 2*x^2/m^2 ≤ 2*reachFactor^2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hm)];linarith only [H]
    unfold E
    linarith only [hu,p.ok.small hx]
  rw [show E 0 = 0 by simp [E],exp_zero,one_mul] at H
  apply le_of_mul_le_mul_left _ (exp_pos (-(2+2*reachFactor^2)))
  have hs := p.start
  unfold seed at hs
  linarith only [H,hs,mul_le_mul_of_nonneg_right (exp_le_exp.mpr hu) (p.zpos hx).le]

lemma z_back (p : u.Layer m y) (hx : x ∈ u.s.I) (ht : t ∈ u.s.I) (h : t ≤ x) :
    u.z t ≤ 2*u.z x := by
  let G (t : ℝ) := (1+4*t)*u.z t
  have hc : ContinuousOn G u.s.I :=
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).mul p.zcont
  have H : G t ≤ G x := by
    apply growth h (hc.mono (subspan ht hx))
    intro v hv
    have hi := inside ht hx hv
    have hs := interior_subset hi
    refine ⟨_,(((hasDerivAt_id' v).const_mul 4).const_add 1).mul (p.z' hi),?_⟩
    have h₁ := p.z_lower_rate hs le_rfl (show 0*u.D v ≤ u.z v by rw [zero_mul];exact (p.zpos hs).le)
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1+4*v by linarith only [hs.1])
    linarith only [h₂,mul_le_mul_of_nonneg_right (p.ok.small hs) (p.zpos hs).le,p.zpos hs]
  unfold G at H
  linarith only [H,mul_nonneg ht.1 (p.zpos ht).le,
    mul_le_mul_of_nonneg_right (p.ok.small hx) (p.zpos hx).le,p.zpos hx]

lemma J_initial (p : u.Layer m y) : u.J 0 ≤ 1 := by
  have hb : 0 < 1-u.s.b := by linarith [le_abs_self u.s.b,p.ok.short_b]
  have hf : 0 < u.fraction 0 := pos_of_mul_pos_left (p.normalized.symm ▸ zero_lt_one) hb.le
  have hF : 0 < u.F 0 := by
    have h := mul_pos hf (p.zpos p.zero)
    rw [p.frac_eq p.zero] at h
    exact pos_of_mul_pos_right h (p.Dpos p.zero).le
  exact (sub_pos.mp hF).le

lemma J_le (p : u.Layer m y) (ht : t ∈ u.s.I) : u.J t ≤ 1 :=
  (p.J_anti p.zero ht ht.1).trans p.J_initial

lemma F_nonneg (p : u.Layer m y) (ht : t ∈ u.s.I) : 0 ≤ u.F t := sub_nonneg.mpr (p.J_le ht)
lemma F_le (p : u.Layer m y) (ht : t ∈ u.s.I) : u.F t ≤ 1 := sub_le_self _ (p.Jpos _ ht).le

end Run.Layer

end I41.Count
