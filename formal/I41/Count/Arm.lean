module

public import I41.Count.Bounds

@[expose] public section

/-! One oriented half of a crossing. All coefficient hypotheses in Arm.Ok
are verified below for the two halves of every nearby five-parameter field.
No estimate of any return derivative occurs in these hypotheses. -/
noncomputable section
open Set Real Function Filter Topology
namespace I41.Count
open Circuit
set_option maxRecDepth 4096

def tiny : ℝ := (1/10:ℝ)^100

lemma tiny_pos : 0 < tiny := by unfold tiny; positivity

lemma tiny_le : tiny ≤ 1/1000000 := by norm_num [tiny]

structure Arm where
  T : ℝ
  e : ℝ
  a : ℝ
  b : ℝ
  d : ℝ
  k : ℝ → ℝ
  A : ℝ → ℝ
  w : ℝ → ℝ
  c : ℝ → ℝ
  w₁ : ℝ → ℝ
  c₁ : ℝ → ℝ
  c₂ : ℝ → ℝ

namespace Arm
variable (s : Arm)
def I := Icc 0 s.T
def f (t : ℝ) := t*s.w t
def l (t : ℝ) := s.e*(-s.d/t+t*s.c t)
def j (t : ℝ) := s.e*s.w t*(-s.d+t^2*s.c t)
def L (t : ℝ) := s.d/t+t
def l₁ (t : ℝ) := s.e*(s.d/t^2+s.c t+t*s.c₁ t)
def l₂ (t : ℝ) := s.e*(-2*s.d/t^3+2*s.c₁ t+t*s.c₂ t)
def H (t : ℝ) := s.l₁ t/s.f t
def H₁ (t : ℝ) := (s.l₂ t*s.f t-s.l₁ t*(s.w t+t*s.w₁ t))/(s.f t)^2

lemma j_eq {t : ℝ} (ht : t ≠ 0) : s.j t = s.f t*s.l t := by
  unfold j f l; field_simp

structure Ok : Prop where
  pos : 0 < s.T
  short : s.T ≤ tiny
  sign : s.e = 1 ∨ s.e = -1
  common : |s.b| < tiny
  start : s.A 0 = s.a
  k_cont : ContinuousOn s.k s.I
  k_bound : ∀ t ∈ s.I, |s.k t| < 2
  w_bound : ∀ t ∈ s.I, s.w t ∈ Ioo (99/100) (101/100)
  w₁_bound : ∀ t ∈ s.I, |s.w₁ t| < 10
  c_bound : ∀ t ∈ s.I, s.c t ∈ Ioo (5/2) (7/2)
  c₁_bound : ∀ t ∈ s.I, |s.c₁ t| < 10
  c₂_bound : ∀ t ∈ s.I, |s.c₂ t| < 100
  w_deriv : ∀ t ∈ s.I, HasDerivAt s.w (s.w₁ t) t
  c_deriv : ∀ t ∈ s.I, HasDerivAt s.c (s.c₁ t) t
  c₁_deriv : ∀ t ∈ s.I, HasDerivAt s.c₁ (s.c₂ t) t
  A_deriv : ∀ t ∈ s.I, HasDerivAt s.A (s.k t*s.A t+s.f t*s.b+s.j t) t

variable {s : Arm} {t : ℝ}
lemma Ok.zero (p : s.Ok) : 0 ∈ s.I := left_mem_Icc.mpr p.pos.le
lemma Ok.last (p : s.Ok) : s.T ∈ s.I := right_mem_Icc.mpr p.pos.le
lemma Ok.small (p : s.Ok) (ht : t ∈ s.I) : t ≤ 1/1000000 := ht.2.trans (p.short.trans tiny_le)
lemma Ok.e_sq (p : s.Ok) : s.e^2 = 1 := by rcases p.sign with h|h <;> rw [h] <;> norm_num
lemma Ok.abs_e (p : s.Ok) : |s.e| = 1 := by rcases p.sign with h|h <;> simp [h]
lemma Ok.w_pos (p : s.Ok) (ht : t ∈ s.I) : 0 < s.w t :=
  (by norm_num : (0:ℝ) < 99/100).trans (p.w_bound _ ht).1
lemma Ok.f_bounds (p : s.Ok) (ht : t ∈ s.I) : 99/100*t ≤ s.f t ∧ s.f t ≤ 101/100*t := by
  unfold f
  obtain ⟨h₁,h₂⟩ := p.w_bound _ ht
  constructor <;> nlinarith [ht.1]
lemma Ok.f_pos (p : s.Ok) (ht : t ∈ s.I) (h : 0 < t) : 0 < s.f t :=
  mul_pos h (p.w_pos ht)
lemma Ok.f_nonneg (p : s.Ok) (ht : t ∈ s.I) : 0 ≤ s.f t :=
  mul_nonneg ht.1 (p.w_pos ht).le
lemma Ok.A_cont (p : s.Ok) : ContinuousOn s.A s.I :=
  fun _ ht => (p.A_deriv _ ht).continuousAt.continuousWithinAt
lemma Ok.w_cont (p : s.Ok) : ContinuousOn s.w s.I :=
  fun _ ht => (p.w_deriv _ ht).continuousAt.continuousWithinAt
lemma Ok.f_cont (p : s.Ok) : ContinuousOn s.f s.I := continuousOn_id.mul p.w_cont
lemma Ok.c_cont (p : s.Ok) : ContinuousOn s.c s.I :=
  fun _ ht => (p.c_deriv _ ht).continuousAt.continuousWithinAt
lemma Ok.j_cont (p : s.Ok) : ContinuousOn s.j s.I := by
  have := p.w_cont
  have := p.c_cont
  unfold j; fun_prop
end Arm

def axis (θ : Params) (e t : ℝ) := pivot θ+e*t

def side (b : Block) (θ : Params) (e : ℝ) : Arm where
  T := b.δ-e*pivot θ
  e := e
  a := a θ
  b := lin θ
  d := d θ
  k t := e*k θ (axis θ e t)
  A t := A θ (axis θ e t)
  w t := wt θ (pivot θ) (axis θ e t)
  c t := coeff θ (pivot θ) (axis θ e t)
  w₁ t := e*wtV θ (pivot θ) (axis θ e t)
  c₁ t := e*coeffV θ (pivot θ) (axis θ e t)
  c₂ t := coeffVV θ (pivot θ) (axis θ e t)

variable {b : Block} {θ : Params} {e t : ℝ}

lemma axis_deriv (θ : Params) (e t : ℝ) : HasDerivAt (axis θ e) e t :=
  (((hasDerivAt_id' t).const_mul e).const_add _).congr_deriv (by ring)

lemma side_length (h : Regular b θ) (he : e = 1 ∨ e = -1) :
    b.δ/2 < (side b θ e).T ∧ (side b θ e).T < 2*b.δ := by
  have hp := abs_lt.mp h.central
  change b.δ/2 < b.δ-e*pivot θ ∧ b.δ-e*pivot θ < 2*b.δ
  rcases he with rfl|rfl <;> constructor <;> linarith [b.δpos]

lemma axis_mem (h : Regular b θ) (he : e = 1 ∨ e = -1) (ht : t ∈ (side b θ e).I) :
    axis θ e t ∈ b.span := by
  have hp := abs_lt.mp h.central
  change t ∈ Icc 0 (b.δ-e*pivot θ) at ht
  unfold axis
  rcases he with rfl|rfl <;> constructor <;> linarith [b.δpos,ht.1,ht.2]

lemma axis_end (b : Block) (θ : Params) (he : e = 1 ∨ e = -1) :
    axis θ e (side b θ e).T = e*b.δ := by
  change pivot θ+e*(b.δ-e*pivot θ) = _
  rcases he with rfl|rfl <;> ring

lemma N_axis (h : Regular b θ) (he : e = 1 ∨ e = -1) (t : ℝ) :
    e*N θ (axis θ e t) = (side b θ e).f t := by
  rw [N,P_increment θ (pivot θ),h.vanishing,zero_add]
  change _ = t*wt θ (pivot θ) (axis θ e t)
  unfold wt axis
  rcases he with rfl|rfl <;> ring

lemma side_A (h : Regular b θ) (he : e = 1 ∨ e = -1) (ht : t ∈ (side b θ e).I) :
    let s := side b θ e
    HasDerivAt s.A (s.k t*s.A t+s.f t*s.b+s.j t) t := by
  have hp := h.normalized _ (axis_mem h he ht)
  have hs := (lt_trans (by norm_num : (0:ℝ) < 1/2) hp.sec).ne'
  have hl := (lt_trans (by norm_num : (0:ℝ) < 1/2) hp.ell.1).ne'
  have hu := (lt_trans (by norm_num : (0:ℝ) < 1/2) hp.p₁).ne'
  refine ((A_deriv hl).comp t (axis_deriv θ e t)).congr_deriv ?_
  change (k θ _*A θ _ + Q θ _/ell θ _^2)*e =
    e*k θ (axis θ e t)*A θ (axis θ e t)+t*wt θ (pivot θ) (axis θ e t)*common θ (pivot θ)+
    e*wt θ (pivot θ) (axis θ e t)*(-pole θ (pivot θ)+t^2*coeff θ (pivot θ) (axis θ e t))
  rw [Q_split hu hs,show axis θ e t-pivot θ = e*t by unfold axis; ring,wt]
  rcases he with rfl|rfl <;> ring

lemma side_ok (h : Regular b θ) (he : e = 1 ∨ e = -1) : (side b θ e).Ok := by
  have H : ∀ t ∈ (side b θ e).I, Normal θ (axis θ e t) := fun _ ht =>
    h.normalized _ (axis_mem h he ht)
  have hL := side_length h he
  have ha : |e| = 1 := by rcases he with rfl|rfl <;> norm_num
  refine ⟨(half_pos b.δpos).trans hL.1,hL.2.le.trans h.short,he,h.common_small,?_,?_,?_,
    fun _ ht => (H _ ht).weight,?_,fun _ ht => (H _ ht).c,?_,fun _ ht => (H _ ht).ddc,
    ?_,?_,?_,fun _ ht => side_A h he ht⟩
  · change A θ (axis θ e 0) = a θ
    simp [axis,a]
  · apply continuousOn_const.mul
    have he' : ContinuousOn (fun t => ell θ (axis θ e t)) (side b θ e).I := by
      unfold ell axis; fun_prop
    have hs' : ContinuousOn (fun t => S θ (axis θ e t)) (side b θ e).I := by
      unfold S axis; fun_prop
    exact hs'.div he' (fun t ht => (h.ell_pos (axis_mem h he ht)).ne')
  · intro t ht
    change |e*k θ (axis θ e t)| < _
    rw [abs_mul,ha,one_mul]
    exact (H _ ht).small
  · intro t ht
    change |e*wtV θ (pivot θ) (axis θ e t)| < _
    rw [abs_mul,ha,one_mul]
    exact (H _ ht).dw
  · intro t ht
    change |e*coeffV θ (pivot θ) (axis θ e t)| < _
    rw [abs_mul,ha,one_mul]
    exact (H _ ht).dc
  · intro t ht
    have hd := wt_deriv (pivot θ) (h.ell_pos (axis_mem h he ht)).ne'
    exact (hd.comp t (axis_deriv θ e t)).congr_deriv (mul_comm _ _)
  · intro t ht
    have hd := coeff_deriv ((lt_trans (by norm_num : (0:ℝ) < 1/2) (H _ ht).sec).ne')
    exact (hd.comp t (axis_deriv θ e t)).congr_deriv (mul_comm _ _)
  · intro t ht
    have hd := coeffV_deriv ((lt_trans (by norm_num : (0:ℝ) < 1/2) (H _ ht).sec).ne')
    refine ((hd.comp t (axis_deriv θ e t)).const_mul e).congr_deriv ?_
    change e*(_*e) = coeffVV θ (pivot θ) (axis θ e t)
    rcases he with rfl|rfl <;> ring

end I41.Count
