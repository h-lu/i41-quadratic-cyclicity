module

public import I41.Count.Wide

@[expose] public section

/-! A loss of first variation on a dyadic interval forces a negative
oriented drift. The estimates are on unmodified halves of the trajectory. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
set_option maxRecDepth 4096

namespace Run
variable {u : Run} {m r N t x ρ : ℝ}

lemma Valid.drop (p : u.Valid) (hr : 0 < r) (hs : r ∈ u.s.I) (hN : 0 < N)
    (hl : ∀ t ∈ Ioo (r/2) r, (u.D t)^2 ≤ N*r^2*u.z t) :
    u.J r ≤ 8*N*(u.J 0-u.J r) := by
  have hy : r/2 ∈ u.s.I := ⟨(half_pos hr).le,(half_le_self hr.le).trans hs.2⟩
  let G (t : ℝ) := -u.J r/(4*N*r)*t
  have hG (t : ℝ) : HasDerivAt G (-u.J r/(4*N*r)) t :=
    ((hasDerivAt_id' t).const_mul _).congr_deriv (by ring)
  have h : u.J r-u.J (r/2) ≤ G r-G (r/2) := by
    apply compare_change (half_le_self hr.le) (p.Jcont.mono (subspan hy hs))
      (fun t _ => (hG t).continuousAt.continuousWithinAt)
    intro t ht
    have hi := inside hy hs ht
    have hx := interior_subset hi
    refine ⟨_,_,p.J' t hi,hG t,?_⟩
    rw [neg_div,neg_le_neg_iff,mass,
      div_le_div_iff₀ (by positivity) (sq_pos_of_pos (p.Dpos hx))]
    have hf : r/4 ≤ u.s.f t := by linarith only [ht.1,hr,(p.ok.f_bounds hx).1]
    have hu := mul_le_mul_of_nonneg_left (hl _ ht) (p.Jpos _ hs).le
    have hv := mul_le_mul hf (p.J_anti hx hs ht.2.le) (p.Jpos _ hs).le (p.ok.f_nonneg hx)
    linarith only [hu,mul_le_mul_of_nonneg_right hv
      (show 0 ≤ 4*N*r*u.z t by have := p.zpos hx; positivity)]
  have he : G r-G (r/2) = -u.J r/(8*N) := by
    unfold G; field_simp; ring
  rw [he,le_div_iff₀ (by positivity)] at h
  linarith only [h,mul_le_mul_of_nonneg_left (p.J_anti p.zero hy hy.1) hN.le]

lemma Wide.drop (p : u.Wide m r) (hr : r ≤ m/100) (hs : r ∈ u.s.I)
    (hj : u.J 0 = 1) : 1/100000 ≤ 1-u.J r := by
  have h : u.J r ≤ 8*10000*(u.J 0-u.J r) := by
    apply p.toValid.drop p.rpos hs (by norm_num)
    intro t ht
    have hx : t ∈ u.s.I := ⟨(half_pos p.rpos).le.trans ht.1.le,ht.2.le.trans hs.2⟩
    have hd := pow_le_pow_left₀ (p.Dpos hx).le (p.D_upper hr hx ht.2.le) 2
    have hz := mul_le_mul_of_nonneg_left (p.z_lower hx) (sq_nonneg r)
    linarith only [hd,hz,mul_nonneg (sq_nonneg m) (sq_nonneg r),
      mul_nonneg (sq_nonneg t) (sq_nonneg r)]
  linarith only [h,hj]

lemma Valid.drift_bound (p : u.Valid) {x : ℝ} (a b c : ℝ) (ha : a ∈ u.s.I) (hb : b ∈ u.s.I) (hab : a ≤ b)
    (hb' : b ≤ x) (hc : ∀ t ∈ Ioo a b, c ≤ u.s.d/t) :
    u.s.e*(u.U b-u.U a) ≤ (4*x-c)*(u.J a-u.J b) := by
  have h₀ : u.s.e*u.U b-u.s.e*u.U a ≤
      (c-4*x)*u.J b-(c-4*x)*u.J a := by
    apply compare_change hab ((continuousOn_const.mul p.Ucont).mono (subspan ha hb))
      ((continuousOn_const.mul p.Jcont).mono (subspan ha hb))
    intro t ht
    have hi := inside ha hb ht
    have hs' := interior_subset hi
    refine ⟨_,_,(p.U' t hi).const_mul _,(p.J' t hi).const_mul _,?_⟩
    rw [p.drift_eq hi,← mul_assoc,Arm.l,← mul_assoc,← sq,p.ok.e_sq,one_mul]
    have h₁ : -u.s.d/t+t*u.s.c t ≤ 4*x-c := by
      rw [neg_div]
      linarith only [hc _ ht,mul_le_mul_of_nonneg_left (p.ok.c_bound _ hs').2.le hs'.1,
        ht.2,hb',hs'.1]
    linarith only [mul_le_mul_of_nonneg_right h₁ (p.mass_nonneg hs')]
  linarith only [h₀]

lemma Valid.early_drift (p : u.Valid) (hd : 0 ≤ u.s.d) (hr : 0 < r) (hs : r ∈ u.s.I)
    (h : r ≤ x) (hx : x ∈ u.s.I) :
    u.s.e*(u.U x-u.U 0) ≤ 4*x*(u.J 0-u.J x)-u.s.d/r*(u.J 0-u.J r) := by
  have h₁ := p.drift_bound 0 r (u.s.d/r) p.zero hs hr.le h
    (fun _ ht => div_le_div_of_nonneg_left hd ht.1 ht.2.le)
  have h₂ := p.drift_bound r x 0 hs hx h le_rfl (fun _ ht => div_nonneg hd (hr.trans ht.1).le)
  linarith only [h₁,h₂]

end Run

def cost (ρ C : ℝ) := 8+1/ρ+|C|

lemma cost_large {ρ : ℝ} (hp : 0 < ρ) (C : ℝ) : 8 ≤ cost ρ C := by
  unfold cost
  linarith [abs_nonneg C,show 0 < 1/ρ by positivity]

def Run.score (u : Run) (c : ℝ) :=
  u.s.e*(u.first-c*u.gain-u.U 0-u.s.b)

namespace Run.Pinned
variable {u : Run} {r t x ρ c C : ℝ}

lemma ratio (p : u.Pinned ρ) : 0 ≤ u.terminal/u.D u.s.T ∧ u.terminal/u.D u.s.T ≤ 1/ρ :=
  ⟨div_nonneg (p.pos.le.trans p.height.1) (p.Dpos p.last).le,
    div_le_div₀ zero_le_one p.height.2 p.pos p.den.1⟩

lemma first_error (p : u.Pinned ρ) (hc : |c| ≤ |C|) :
    |u.first-c*u.gain-u.U u.s.T-u.s.b| ≤ (2+1/ρ+|C|)*u.J u.s.T := by
  have he : u.first-c*u.gain-u.U u.s.T-u.s.b =
      -(1+u.s.b-u.terminal/u.D u.s.T+c*u.terminal)*u.J u.s.T := by
    unfold first K gain terminal;ring
  rw [he,abs_mul,abs_neg,abs_of_pos (p.Jpos _ p.last)]
  apply mul_le_mul_of_nonneg_right _ (p.Jpos _ p.last).le
  have h₁ : |1+u.s.b| ≤ 2 := by
    have h := abs_add_le (1:ℝ) u.s.b
    rw [abs_one] at h
    linarith [p.ok.short_b]
  have h₂ : |c*u.terminal| ≤ |C| := by
    rw [abs_mul,abs_of_pos (p.pos.trans_le p.height.1)]
    simpa only [mul_one] using mul_le_mul hc p.height.2 (p.pos.le.trans p.height.1) (abs_nonneg C)
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h₁ ?_)) h₂)
  rw [abs_of_nonneg p.ratio.1];exact p.ratio.2

lemma score_bound (p : u.Pinned ρ) (hd : 0 ≤ u.s.d) (hj : u.J 0 = 1)
    (hc : |c| ≤ |C|) (hr : 0 < r) (hs : r ∈ u.s.I) (h : r ≤ x) (hx : x ∈ u.s.I) :
    u.score c ≤ 4*x + cost ρ C*u.J x - u.s.d/r*(1-u.J r) := by
  have h₁ := p.early_drift hd hr hs h hx
  rw [hj] at h₁
  have h₂ := p.drift_bound x u.s.T 0 hx p.last hx.2 le_rfl
    (fun _ ht => div_nonneg hd ((hr.trans_le h).trans ht.1).le)
  have h₃ : u.s.e*(u.first-c*u.gain-u.U u.s.T-u.s.b) ≤ (2+1/ρ+|C|)*u.J u.s.T := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,p.ok.abs_e,one_mul];exact p.first_error hc
  have h₄ := mul_le_mul_of_nonneg_left (p.J_anti hx p.last hx.2)
    (show 0 ≤ 2+1/ρ+|C| by have := p.pos;positivity)
  unfold score cost
  linarith only [h₁,h₂,h₃,h₄,mul_pos (hr.trans_le h) (p.Jpos _ hx),
    mul_le_mul_of_nonneg_right (p.ok.small p.last) (p.Jpos _ hx).le,
    mul_pos p.ok.pos (p.Jpos _ p.last),p.Jpos _ hx]

lemma score_default (p : u.Pinned ρ) (hd : 0 ≤ u.s.d) (hj : u.J 0 = 1)
    (hc : |c| ≤ |C|) (hx : 0 < x) (hs : x ∈ u.s.I) :
    u.score c ≤ 4*x+cost ρ C*u.J x := by
  have h := p.score_bound hd hj hc hx hs le_rfl hs
  have h₁ := p.J_anti p.zero hs hx.le
  rw [hj] at h₁
  exact h.trans (sub_le_self _ (mul_nonneg (div_nonneg hd hx.le) (sub_nonneg.mpr h₁)))

lemma score_wide (p : u.Pinned ρ) {m : ℝ} (q : u.Wide m r)
    (hj : u.J 0 = 1) (hc : |c| ≤ |C|) (hr : r ≤ m/100)
    (hs : r ∈ u.s.I) (hg : 200000*cost ρ C ≤ u.s.d/r) :
    u.score c < 0 := by
  have h := p.score_bound q.pole hj hc q.rpos hs le_rfl hs
  have H := cost_large p.pos C
  have h₁ := mul_le_mul hg (q.drop hr hs hj) (by norm_num) (div_nonneg q.pole q.rpos.le)
  have h₂ := p.J_anti p.zero hs q.rpos.le
  rw [hj] at h₂
  linarith only [h,h₁,H,p.ok.small hs,
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ cost ρ C by linarith)]

end Run.Pinned

end I41.Count
