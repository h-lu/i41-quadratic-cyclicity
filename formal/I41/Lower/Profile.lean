module

public import I41.Lower.InnerLimit

@[expose] public section

/-! The limiting solution of a signed half-passage, including its regularity
at the transition from the negative action coordinate to the positive arm. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Lower

lemma action_right_zero {e : ℝ} (he : 0 < e) : StrictMonoOn (action e) (Ico 0 e) := by
  have sub : Ico (0:ℝ) e ⊆ Ioo (-1) e := fun _ h => ⟨by linarith [h.1],h.2⟩
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _) ((action_cont he).mono sub) ?_
  intro x hx
  have hm := interior_subset hx
  rw [interior_Ico] at hx
  rw [(action_deriv he (sub hm)).deriv]
  exact mul_pos (factor_pos he) (div_pos hx.1 (cubic_pos he (sub hm)))

namespace Plan

structure Leg (d : Plan) (k s b : ℝ) : Prop where
  he : 0 < d.e
  hk : 0 < k
  hs : s ≠ 0
  hit : b/s ∈ Ioo (0:ℝ) 1
  good : ∀ t ∈ Icc 0 (b/s), s*t ∈ Ioo (-1) d.e ∧ k < d.P (s*t)

def core (d : Plan) (b x : ℝ) := (action d.e x - action d.e b) / factor d.e
def tail (d : Plan) (k b x : ℝ) := ((x^2-b^2)/2)/d.guard k x
def profile (d : Plan) (k s b t : ℝ) :=
  if t ≤ b/s then d.core b (s*t) else d.tail k b (s*t)
def limitEq (d : Plan) (k s t y : ℝ) := s*d.innerLimit k (s*t) y
def centralEq (d : Plan) (k s ρ t y : ℝ) := s*d.innerRhs k ρ (s*t) y
def arm (d : Plan) (k s ρ b : ℝ) := solve (d.centralEq k s ρ) (d.core b 0)
def armHeight (d : Plan) (k s ρ b t : ℝ) := d.eta k ρ (s*t) (d.arm k s ρ b t)

variable {d : Plan} {k s b t : ℝ}

namespace Leg

lemma eq_b (h : d.Leg k s b) : s*(b/s) = b := mul_div_cancel₀ b h.hs

lemma at_b (h : d.Leg k s b) : b ∈ Ioo (-1) d.e ∧ k < d.P b := by
  simpa only [h.eq_b] using h.good _ ⟨h.hit.1.le,le_rfl⟩

lemma core_neg (h : d.Leg k s b) (ht : t ∈ Ico 0 (b/s)) : d.core b (s*t) < 0 := by
  apply div_neg_of_neg_of_pos _ (factor_pos h.he)
  apply sub_neg.mpr
  have hx := (h.good _ (Ico_subset_Icc_self ht)).1
  have hb := h.at_b.1
  rcases lt_or_gt_of_ne h.hs with hs|hs
  · have hl := mul_lt_mul_of_neg_left ht.2 hs
    rw [h.eq_b] at hl
    have hn := mul_nonpos_of_nonpos_of_nonneg hs.le ht.1
    exact action_left h.he ⟨hb.1,hl.le.trans hn⟩ ⟨hx.1,hn⟩ hl
  · have hl := mul_lt_mul_of_pos_left ht.2 hs
    rw [h.eq_b] at hl
    have hn := mul_nonneg hs.le ht.1
    exact action_right_zero h.he ⟨hn,hx.2⟩ ⟨hn.trans hl.le,hb.2⟩ hl

lemma tail_pos (h : d.Leg k s b) (ht : b/s < t) : 0 < d.tail k b (s*t) := by
  have hl := mul_lt_mul_of_pos_left (show (b/s)^2 < t^2 by nlinarith [h.hit.1])
    (sq_pos_of_ne_zero h.hs)
  rw [← mul_pow,← mul_pow,h.eq_b] at hl
  exact div_pos (div_pos (sub_pos.mpr hl) (by norm_num)) (d.guard_pos h.hk _)

lemma core_hit (h : d.Leg k s b) : d.core b (s*(b/s)) = 0 := by simp [core,h.eq_b]
lemma tail_hit (h : d.Leg k s b) : d.tail k b (s*(b/s)) = 0 := by simp [tail,h.eq_b]
lemma early (_h : d.Leg k s b) (ht : t ≤ b/s) :
    d.profile k s b t = d.core b (s*t) := by rw [profile,ite_eq_left ht]
lemma late (h : d.Leg k s b) (ht : b/s ≤ t) :
    d.profile k s b t = d.tail k b (s*t) := by
  rcases ht.eq_or_lt with rfl|ht
  · rw [h.early le_rfl,h.core_hit,h.tail_hit]
  · rw [profile,ite_eq_right ht.not_ge]

lemma profile_start (h : d.Leg k s b) : d.profile k s b 0 = d.core b 0 := by
  rw [h.early h.hit.1.le,mul_zero]

lemma profile_end (h : d.Leg k s b) :
    d.guard k (s*1)*max (d.profile k s b 1) 0 = (s^2-b^2)/2 := by
  rw [h.late h.hit.2.le,max_eq_left (h.tail_pos h.hit.2).le,mul_one,tail,
    mul_div_cancel₀ _ (d.guard_pos h.hk _).ne']

lemma safe (h : d.Leg k s b) (ht : t ∈ T) :
    k < d.P (s*t) ∨ 0 < d.profile k s b t := by
  rcases le_or_gt t (b/s) with he|he
  · exact Or.inl (h.good t ⟨ht.1,he⟩).2
  · exact Or.inr (by rw [h.late he.le]; exact h.tail_pos he)

lemma core_ode (h : d.Leg k s b) (ht : t ∈ Icc 0 (b/s)) :
    HasDerivAt (fun v => d.core b (s*v)) (d.limitEq k s t (d.profile k s b t)) t := by
  obtain ⟨hx,hk⟩ := h.good t ht
  have hc : d.core b (s*t) ≤ 0 := by
    rcases ht.2.eq_or_lt with h₁|h₁
    · rw [h₁,h.core_hit]
    · exact (h.core_neg ⟨ht.1,h₁⟩).le
  have hd := (action_deriv h.he hx).comp t ((hasDerivAt_id' t).const_mul s)
  apply ((hd.sub_const (action d.e b)).div_const (factor d.e)).congr_deriv
  rw [h.early ht.2,limitEq,innerLimit,max_eq_right hc,guard_eq hk.le]
  have hn := factor_pos h.he
  have hp := cubic_pos h.he hx
  unfold rate P
  field_simp
  ring

lemma tail_ode (h : d.Leg k s b) (ht : b/s ≤ t) :
    HasDerivAt (fun v => d.tail k b (s*v)) (d.limitEq k s t (d.profile k s b t)) t := by
  have hc : 0 ≤ d.tail k b (s*t) := by
    rcases ht.eq_or_lt with h₁|h₁
    · rw [← h₁,h.tail_hit]
    · exact (h.tail_pos h₁).le
  have hx := (hasDerivAt_id' t).const_mul s
  have hd := (d.guard_deriv k (s*t)).comp t hx
  have hp := d.guard_pos h.hk (s*t)
  apply ((((hx.pow 2).sub_const (b^2)).div_const 2).div hd hp.ne').congr_deriv
  rw [h.late ht,limitEq,innerLimit,max_eq_left hc]
  simp only [comp_apply,Pi.pow_apply,tail]
  field_simp
  ring

lemma profile_sol (h : d.Leg k s b) : Sol (d.limitEq k s) (d.core b 0) (d.profile k s b) := by
  refine ⟨h.profile_start,fun t ht => ?_⟩
  have h₁ : ∀ v ≤ b/s, d.profile k s b v = d.core b (s*v) := fun _ hv => h.early hv
  have h₂ : ∀ v ≥ b/s, d.profile k s b v = d.tail k b (s*v) := fun _ hv => h.late hv
  rcases lt_trichotomy t (b/s) with ha|rfl|ha
  · apply HasDerivAt.hasDerivWithinAt
    apply (h.core_ode ⟨ht.1,ha.le⟩).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ha] with v hv
    exact h₁ v (le_of_lt hv)
  · have hl := (h.core_ode (t := b/s) ⟨h.hit.1.le,le_rfl⟩).hasDerivWithinAt
      (s := Iic (b/s)) |>.congr h₁ (h.early le_rfl)
    have hr := (h.tail_ode le_rfl).hasDerivWithinAt
      (s := Ici (b/s)) |>.congr h₂ (h.late le_rfl)
    exact (hl.union hr).mono (by rw [Iic_union_Ici]; exact subset_univ _)
  · apply HasDerivAt.hasDerivWithinAt
    apply (h.tail_ode ha.le).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ha] with v hv
    exact h₂ v (le_of_lt hv)

end Leg
end Plan
end I41.Lower
