module

public import I41.Count.Root

@[expose] public section

/-! Uniform control outside a fixed small central interval. Direct
estimates of D J on the positive side and (z+E) J on the negative
side avoid exponential constants at the outer sections. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
open Circuit
set_option maxRecDepth 4096

structure Outer (s : Arm) (x : ℝ) : Prop where
  pos : 0 < x
  mem : x ∈ s.I
  pole : 0 ≤ s.d
  d : s.d ≤ x^2/100
  a : |s.a| ≤ x^3/100
  b : |s.b| ≤ x/100

namespace Outer
variable {s : Arm} {x t : ℝ}

lemma separation (h : Outer s x) (p : s.Ok) (ht : t ∈ s.I) (hy : x ≤ t) :
    t^3/4 ≤ s.e*s.A t := by
  have H := (p.directed h.pole ht).1
  have ha : -|s.a| ≤ s.e*s.a := by
    have he : |s.e*s.a| = |s.a| := by rw [abs_mul,p.abs_e,one_mul]
    exact (abs_le.mp he.le).1
  have hb := mul_le_mul_of_nonneg_right (h.b.trans (div_le_div_of_nonneg_right hy (by norm_num)))
    (sq_nonneg t)
  have hd := mul_le_mul_of_nonneg_right (h.d.trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ h.pos.le hy 2) (by norm_num))) ht.1
  have hh := h.a.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ h.pos.le hy 3) (by norm_num))
  linarith only [H,ha,hb,hd,hh,mul_le_mul_of_nonneg_left (p.small ht) (abs_nonneg s.a),
    pow_nonneg ht.1 3]

lemma force (h : Outer s x) (p : s.Ok) (he : s.e = 1) (ht : t ∈ s.I) (hy : x ≤ t) :
    0 ≤ s.f t*s.b+s.j t := by
  have hp := h.pos.trans_le hy
  rw [s.j_eq hp.ne',← mul_add]
  apply mul_nonneg (p.f_nonneg ht)
  rw [Arm.l,he,one_mul,neg_div]
  have hd : s.d/t ≤ t/100 := by
    rw [div_le_iff₀ hp]
    linarith only [h.d,pow_le_pow_left₀ h.pos.le hy 2]
  linarith only [hd,(abs_le.mp h.b).1,hy,hp,
    mul_le_mul_of_nonneg_left (p.c_bound _ ht).1.le hp.le]

end Outer

namespace Run.Valid
variable {u : Run} {x t E : ℝ}

lemma V_outer (p : u.Valid) (h : Outer u.s x) (he : u.s.e = 1) :
    u.V x ≤ 2*u.V u.s.T := by
  let G (t : ℝ) := (1+4*t)*u.V t
  have H : G x ≤ G u.s.T := by
    have hc : ContinuousOn G u.s.I :=
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).mul p.Vcont
    apply growth h.mem.2 (hc.mono (subspan h.mem p.last))
    intro t ht
    have hi := inside h.mem p.last ht
    have hs := interior_subset hi
    refine ⟨_,((((hasDerivAt_id' t).const_mul 4).const_add 1).mul (p.V' hi)),?_⟩
    have H : -2 ≤ u.s.k t+(u.s.f t*u.s.b+u.s.j t)/u.D t :=
      le_add_of_le_of_nonneg (abs_lt.mp (p.ok.k_bound _ hs)).1.le
        (div_nonneg (h.force p.ok he hs ht.1.le) (p.Dpos hs).le)
    have h₁ := mul_le_mul_of_nonneg_left H (show 0 ≤ 1+4*t by linarith [hs.1])
    have h₂ : 0 ≤ 4+(1+4*t)*(u.s.k t+(u.s.f t*u.s.b+u.s.j t)/u.D t) := by
      linarith only [h₁,p.ok.small hs]
    linarith only [mul_nonneg h₂ (p.Vpos hs).le]
  unfold G at H
  linarith only [H,mul_pos h.pos (p.Vpos h.mem),
    mul_le_mul_of_nonneg_right (p.ok.small p.last) (p.Vpos p.last).le,p.Vpos p.last]

lemma weighted_J (p : u.Valid) (hx : x ∈ u.s.I) (hE : 0 ≤ E)
    (ha : ∀ t ∈ Icc 0 x, u.s.A t ≤ E) :
    (u.z x+E)*u.J x ≤ 2*((u.z 0+E)*u.J 0) := by
  let G (t : ℝ) := (1-2*t)*((u.z t+E)*u.J t)
  have hc : ContinuousOn G u.s.I :=
    (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).mul
      ((p.zcont.add continuousOn_const).mul p.Jcont)
  have H : G x ≤ G 0 := by
    have H' : (-G) 0 ≤ (-G) x := by
      apply growth hx.1 (hc.neg.mono (subspan p.zero hx))
      intro t ht
      have hi := inside p.zero hx ht
      have hs := interior_subset hi
      refine ⟨_,((((hasDerivAt_id' t).const_mul 2).const_sub 1).mul
        (((p.z' hi).add_const E).mul (p.J' _ hi))).neg,neg_nonneg.mpr ?_⟩
      have hd := p.Dpos hs
      have he : (u.s.k t*u.z t+u.s.f t*u.z t/u.D t)*u.J t+(u.z t+E)*(-u.mass t) =
          u.s.k t*u.z t*u.J t+(u.s.A t-E)*u.mass t := by
        have hv : u.D t = u.z t+u.s.A t := rfl
        unfold mass
        field_simp
        rw [hv]
        ring
      rw [he,Pi.mul_apply]
      have h₁ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ha t (Ioo_subset_Icc_self ht)))
        (p.mass_nonneg hs)
      have h₂ := mul_le_mul_of_nonneg_right (abs_lt.mp (p.ok.k_bound _ hs)).2.le
        (mul_pos (p.zpos hs) (p.Jpos _ hs)).le
      have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₂ h₁)
        (show 0 ≤ 1-2*t by linarith [p.ok.small hs])
      linarith only [h₃,mul_nonneg hE (p.Jpos _ hs).le,
        mul_pos ht.1 (mul_pos (p.zpos hs) (p.Jpos _ hs))]
    simpa using H'
  simp only [G,mul_zero,sub_zero,one_mul] at H
  have h₁ := mul_pos (add_pos_of_pos_of_nonneg (p.zpos hx) hE) (p.Jpos _ hx)
  linarith only [H,h₁,mul_le_mul_of_nonneg_right (p.ok.small hx) h₁.le]

end Run.Valid

def Arm.ceiling (s : Arm) := 2*|s.a|+2*s.d+|s.b|

lemma Arm.Ok.ceiling_neg {s : Arm} (p : s.Ok) {x : ℝ} (hx : x ∈ s.I)
    (he : s.e = -1) (hd : 0 ≤ s.d) : s.A x ≤ s.ceiling := by
  have H := (p.directed hd hx).1
  rw [he] at H
  have ht : x ≤ 1 := by linarith [p.small hx]
  unfold ceiling
  linarith only [H,le_abs_self s.a,mul_le_mul_of_nonneg_left (p.small hx) (abs_nonneg s.a),
    abs_nonneg s.a,mul_le_mul_of_nonneg_left ht hd,hd,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 ht 2) (abs_nonneg s.b),pow_nonneg hx.1 3]

namespace Run.Pinned
variable {u : Run} {ρ x : ℝ}

lemma outer_minus (p : u.Pinned ρ) (h : Outer u.s x) (he : u.s.e = -1) (hj : u.J 0 ≤ 1) :
    x^3*u.J x ≤ 8*(u.z 0+u.s.ceiling) := by
  have hc : 0 ≤ u.s.ceiling := by unfold Arm.ceiling; have := h.pole; positivity
  have H := p.weighted_J h.mem hc
    (fun _ ht => p.ok.ceiling_neg (subspan p.zero h.mem ht) he h.pole)
  have Hz : x^3/4 ≤ u.z x := by
    have hs := h.separation p.ok h.mem le_rfl
    rw [he] at hs
    have hd : 0 < u.z x+u.s.A x := p.Dpos h.mem
    linarith only [hs,hd]
  linarith only [H,mul_le_mul_of_nonneg_right Hz (p.Jpos _ h.mem).le,
    mul_nonneg hc (p.Jpos _ h.mem).le,
    mul_le_mul_of_nonneg_left hj (add_pos_of_pos_of_nonneg (p.zpos p.zero) hc).le]

lemma outer_plus (p : u.Pinned ρ) (h : Outer u.s x) (he : u.s.e = 1) :
    x^3*u.J x ≤ 8*u.J u.s.T := by
  have H := p.V_outer h he
  have Hz : x^3/4 ≤ u.D x := by
    have hs := h.separation p.ok h.mem le_rfl
    rw [he] at hs
    unfold D Arm.den
    linarith only [hs,p.zpos h.mem]
  unfold Run.V at H
  linarith only [H,mul_le_mul_of_nonneg_right Hz (p.Jpos _ h.mem).le,
    mul_le_mul_of_nonneg_right p.den.2 (p.Jpos _ p.last).le]

end Run.Pinned

variable {b : Block} {w : Windows b} {θ : Params} {C β ρ h e x : ℝ} {B r : ℝ → ℝ}

lemma Root.tiny_end (p : Root w θ B C β ρ h) (q : Shared b θ r h)
    (hj : (runAt b θ r (-1) h).J 0 ≤ 1) :
    (runAt b θ r 1 h).J (runAt b θ r 1 h).s.T ≤ β/ρ := by
  have hu := p.closing.large_gain p.reg p.input q p.vanishes
  obtain ⟨v₁,v₂⟩ := q.pinned p.reg p.input p.pos p.sections
  have hj' := (v₂.J_anti v₂.zero v₂.last v₂.last.1).trans hj
  have hb := ((p.closing.at_exit p.input).2.1.trans_le (p.closing.at_exit p.input).2.2).le
  have H := mul_le_mul v₂.height.2 hj' (v₂.Jpos _ v₂.last).le zero_le_one
  rw [le_div_iff₀ p.pos,mul_comm]
  unfold Run.gain at hu
  unfold Run.terminal at H
  have h₁ := mul_le_mul_of_nonneg_right v₁.height.1 (v₁.Jpos _ v₁.last).le
  unfold Run.terminal at h₁
  linarith only [hu,h₁,mul_le_mul_of_nonneg_left H hb]

end I41.Count
