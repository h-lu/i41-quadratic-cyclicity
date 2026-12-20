module

public import I41.Count.Outer

@[expose] public section

/-! A quantitative drop when both |a| and z(0) are of order d². -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
open Circuit
set_option maxRecDepth 4096

namespace Run
variable {u : Run} {r t x : ℝ}

structure Narrow (u : Run) (r : ℝ) : Prop extends u.Valid where
  pos : 0 < r
  mem : r ∈ u.s.I
  plus : u.s.e = 1
  pole : 0 < u.s.d
  ratio : u.s.d ≤ r
  tiny : r^2 ≤ u.s.d/100
  height : u.z 0 ≤ r^2
  initial : |u.s.a| ≤ u.s.d*r/100
  common : |u.s.b| *r ≤ u.s.d/100

namespace Narrow

lemma negative (p : u.Narrow r) (ht : t ∈ Ioo (r/2) r) : u.s.A t ≤ 0 := by
  have hs : t ∈ u.s.I := ⟨(half_pos p.pos).le.trans ht.1.le,ht.2.le.trans p.mem.2⟩
  have H := (p.ok.directed p.pole.le hs).2
  rw [p.plus] at H
  have h₁ := mul_le_mul_of_nonneg_left (p.ok.small hs) (abs_nonneg u.s.a)
  have h₂ := mul_le_mul_of_nonneg_left ht.1.le p.pole.le
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 ht.2.le 3) zero_le_one
  linarith only [H,p.initial,h₁,h₂,h₃,le_abs_self u.s.a,abs_nonneg u.s.a,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 ht.2.le 2) (abs_nonneg u.s.b),
    mul_le_mul_of_nonneg_right p.tiny p.pos.le,mul_le_mul_of_nonneg_right p.common p.pos.le,
    mul_pos p.pole p.pos]

lemma A_lower (p : u.Narrow r) (ht : t ∈ u.s.I) (h : t ≤ r) : -5*r^2 ≤ u.s.A t := by
  have H := (abs_le.mp (p.ok.difference_simple p.pole.le ht)).1
  have h₁ := mul_le_mul_of_nonneg_right p.ratio p.pos.le
  have h₂ := mul_le_mul_of_nonneg_left h p.pole.le
  linarith only [H,p.initial,h₁,h₂,neg_le_abs u.s.a,pow_le_pow_left₀ ht.1 h 2,sq_nonneg r]

lemma z_upper (p : u.Narrow r) (hx : x ∈ u.s.I) (h : x ≤ r) :
    u.z x ≤ 31*r^2 := by
  let G (t : ℝ) := (20+100*t)*r^2+10*t^2
  have hG (t : ℝ) : HasDerivAt G (100*r^2+20*t) t := by
    have H := hasDerivAt_id' t
    refine ((((H.const_mul 100).const_add 20).mul_const (r^2)).add
      ((H.pow 2).const_mul 10)).congr_deriv ?_
    ring
  have hu (t : ℝ) (ht : t ∈ u.s.I) (hy : t ≤ r) : G t ≤ 31*r^2 := by
    unfold G
    linarith only [mul_le_mul_of_nonneg_right (p.ok.small ht) (sq_nonneg r),
      pow_le_pow_left₀ ht.1 hy 2,sq_nonneg r]
  refine le_trans (contact hx.1 (p.zcont.mono (subspan p.zero hx))
    (fun t _ => (hG t).continuousAt.continuousWithinAt) ?_ ?_) (hu _ hx h)
  · unfold G; linarith only [p.height,sq_pos_of_pos p.pos]
  · intro t ht he
    have hi := inside p.zero hx ht
    have hs := interior_subset hi
    have hy := ht.2.le.trans h
    refine ⟨_,_,p.z' hi,hG t,?_⟩
    have hz : u.z t/u.D t ≤ 2 := by
      rw [div_le_iff₀ (p.Dpos hs),D,Arm.den]
      unfold G at he
      linarith only [he,p.A_lower hs hy,sq_nonneg r,mul_nonneg ht.1.le (sq_nonneg r),sq_nonneg t]
    have hf := mul_le_mul (p.ok.f_bounds hs).2 hz
      (div_nonneg (p.zpos hs).le (p.Dpos hs).le) (show 0 ≤ 101/100*t by have := ht.1;positivity)
    rw [← mul_div_assoc] at hf
    have hk := mul_le_mul_of_nonneg_right (abs_lt.mp (p.ok.k_bound _ hs)).2.le (p.zpos hs).le
    linarith only [he,hu t hs hy,hf,hk,sq_nonneg r,ht.1]

lemma drop (p : u.Narrow r) (hj : u.J 0 = 1) : 1/300 ≤ 1-u.J r := by
  have H : u.J r ≤ 8*31*(u.J 0-u.J r) := by
    apply p.toValid.drop p.pos p.mem (by norm_num)
    intro t ht
    have hs : t ∈ u.s.I := ⟨(half_pos p.pos).le.trans ht.1.le,ht.2.le.trans p.mem.2⟩
    have hd : u.D t ≤ u.z t := add_le_of_nonpos_right (p.negative ht)
    rw [sq]
    exact mul_le_mul (hd.trans (p.z_upper hs ht.2.le)) hd (p.Dpos hs).le (by positivity)
  linarith only [H,hj]

end Narrow
end Run

variable {b : Block} {w : Windows b} {θ : Params} {C β ρ h e x N r τ : ℝ} {B : ℝ → ℝ}

structure Away (b : Block) (θ : Params) (x : ℝ) : Prop where
  pos : 0 < x
  small : x ≤ b.δ/2
  d : d θ ≤ x^2/100
  a : |a θ| ≤ x^3/100
  lin : |lin θ| ≤ x/100

lemma away_near (hx : 0 < x) (hy : x ≤ b.δ/2) :
    ∀ᶠ θ in 𝓝 Circuit.center, Away b θ x := by
  obtain ⟨ha,hd,hl⟩ := small_coeff
  have H := ha.abs.eventually_lt_const (show |(0:ℝ)| < x^3/100 by rw [abs_zero];positivity)
  have K := hl.abs.eventually_lt_const (show |(0:ℝ)| < x/100 by rw [abs_zero];positivity)
  filter_upwards [H,K,hd.eventually_lt_const (show 0 < x^2/100 by positivity)] with θ h₁ h₂ h₃
  exact ⟨hx,hy,h₃.le,h₁.le,h₂.le⟩

lemma Away.outer (s : Away b θ x) (g : Regular b θ) (hd : 0 ≤ I41.Count.d θ)
    (he : e=1 ∨ e = -1) : Outer (side b θ e) x :=
  ⟨s.pos,⟨s.pos.le,s.small.trans (side_length g he).1.le⟩,hd,s.d,s.a,s.lin⟩

def pad (θ : Params) := 2*|a θ|+2*d θ+|lin θ|

namespace Root

lemma outer_low (p : Root w θ B C β ρ h) (hd : 0 ≤ d θ)
    (s : Away b θ x) (hz : 8*(centralHeight b θ h+pad θ) ≤ τ*x^3)
    (hb : 8*β/ρ ≤ τ*x^3) :
    (half b θ h 1).J x ≤ τ ∧ (half b θ h (-1)).J x ≤ τ := by
  have hj := (p.initial (Or.inr rfl)).le
  have hx := pow_pos s.pos 3
  constructor
  · have h₁ := (p.pin (Or.inl rfl)).outer_plus (s.outer p.reg hd (Or.inl rfl)) rfl
    have h₂ : (half b θ h 1).J (half b θ h 1).s.T ≤ β/ρ := p.tiny_end p.share hj
    apply le_of_mul_le_mul_left _ hx
    rw [mul_div_assoc] at hb
    linarith only [h₁,h₂,hb]
  · have h₁ := (p.pin (Or.inr rfl)).outer_minus (s.outer p.reg hd (Or.inr rfl)) rfl hj
    rw [show (half b θ h (-1)).z 0 = centralHeight b θ h from runAt_initial _ _ _ _ _,
      show (half b θ h (-1)).s.ceiling = pad θ from rfl] at h₁
    apply le_of_mul_le_mul_left _ hx
    linarith only [h₁,hz]

theorem narrow_sign (p : Root w θ B C β ρ h) (hd : 0 < d θ)
    (s : Away b θ x) (q : (half b θ h 1).Narrow r) (hr : r ≤ x)
    (hy : (half b θ h 1).J x ≤ τ ∧ (half b θ h (-1)).J x ≤ τ)
    (he : 8*x+2*cost ρ C*τ < d θ/r*(1/300)) :
    deriv (logSlope b θ B) h < 0 := by
  have h₁ := (p.pin (Or.inl rfl)).score_bound hd.le (p.initial (Or.inl rfl))
    (show |(0:ℝ)| ≤ |C| by rw [abs_zero];exact abs_nonneg _) q.pos q.mem hr
    (s.outer p.reg hd.le (Or.inl rfl)).mem
  have h₂ := (p.pin (Or.inr rfl)).score_default hd.le (p.initial (Or.inr rfl))
    p.closing_bound s.pos (s.outer p.reg hd.le (Or.inr rfl)).mem
  have h₃ := mul_le_mul_of_nonneg_left (q.drop (p.initial (Or.inl rfl))) (div_nonneg hd.le q.pos.le)
  rw [show (half b θ h 1).s.d = d θ from rfl] at h₁
  have hc : 0 ≤ cost ρ C := le_trans (by norm_num) (cost_large p.pos C)
  apply p.score_sign
  linarith only [h₁,h₂,h₃,he,mul_le_mul_of_nonneg_left hy.1 hc,
    mul_le_mul_of_nonneg_left hy.2 hc]

end Root

end I41.Count
