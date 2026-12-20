module

public import I41.Lower.Preparation

@[expose] public section

/-! A single physical quadratic field and a scalar closing equation.
All three legs are solved before a vanishing displacement is used. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Lower.Plan
open Line

def minusT (d : Plan) (k ρ r : ℝ) := d.seam k (-2) ρ (-r)
def plusT (d : Plan) (k ρ r : ℝ) := d.seam k 2 ρ (d.partner r)
def minusW (d : Plan) (k ρ r : ℝ) := d.label k (-2) ρ (-r)
def plusW (d : Plan) (k ρ r : ℝ) := d.label k 2 ρ (d.partner r)
def shoot (d : Plan) (k ρ r : ℝ) := d.plusW k ρ r -
  d.outside ρ (d.minusT k ρ r) (d.plusT k ρ r) (d.minusW k ρ r) 1
def total (d : Plan) (k ρ r : ℝ) :=
  d.armIntegral k (-2) ρ (-r) +
  d.outsideIntegral ρ (d.minusT k ρ r) (d.plusT k ρ r) (d.minusW k ρ r) -
  d.armIntegral k 2 ρ (d.partner r)
def start (d : Plan) (k ρ r : ℝ) := d.armPoint k (-2) ρ (-r) 0
def picture (d : Plan) (k ρ r : ℝ) : Orbit :=
  d.armImage k (-2) ρ (-r) ∪
  d.outerImage ρ (d.minusT k ρ r) (d.plusT k ρ r) (d.minusW k ρ r) ∪
  d.armImage k 2 ρ (d.partner r)

structure Trip (d : Plan) (k ρ r : ℝ) : Prop where
  ready : d.Ready k r
  first : d.Reached k (-2) ρ (-r)
  last : d.Reached k 2 ρ (d.partner r)
  middle : d.Crossing ρ (d.minusT k ρ r) (d.plusT k ρ r) (d.minusW k ρ r)
  marked : d.start k ρ r ∈ d.mark

variable {d : Plan} {k ρ r s b : ℝ} {α : Type*} {l : Filter α} {p u : α → ℝ}

lemma arm_start {ρ s b : ℝ} (h : d.Transit k s ρ b) :
    d.armPoint k s ρ b 0 = d.innerPoint ρ 0 (d.guard k 0 * height ρ (d.core b 0)) := by
  rw [armPoint,armHeight,eta,h.regular.init,mul_zero]

lemma Trip.common (h : d.Trip k ρ r) :
    d.armPoint k 2 ρ (d.partner r) 0 = d.start k ρ r := by
  rw [start,arm_start h.first.toTransit,arm_start h.last.toTransit,h.ready.core_same]

lemma Trip.closed (h : d.Trip k ρ r) (he : d.shoot k ρ r = 0) :
    d.flight ρ (d.start k ρ r) (d.start k ρ r) (d.picture k ρ r) (d.total k ρ r) := by
  have hf := h.first.toTransit.outgoing_flight h.first.hk h.first.hρ (by norm_num)
  have hl := h.last.toTransit.incoming_flight h.last.hk h.last.hρ (by norm_num)
  have hm := h.middle.to_flight
  rw [← sub_eq_zero.mp he] at hm
  unfold minusT minusW plusT plusW at hm
  rw [h.first.match_end,h.last.match_end] at hm
  rw [h.common] at hl
  have ha := Ride.join hf hm (d.corrected_cont _) h.first.end_not_mark
  rw [total,sub_eq_add_neg]
  exact Ride.join ha hl (d.corrected_cont _) h.last.end_not_mark

lemma Trip.hyperbolic (h : d.Trip k ρ r) (he : d.shoot k ρ r = 0) (hn : d.total k ρ r ≠ 0) :
    IsPeriodicOrbit (d.field ρ) (d.picture k ρ r) ∧
    IsHyperbolic (d.field ρ) (d.picture k ρ r) ∧ d.picture k ρ r ∩ d.mark = {d.start k ρ r} :=
  (h.closed he).closed h.marked hn

lemma Trip.inj {v : ℝ} (h : d.Trip k ρ r) (g : d.Trip k ρ v)
    (he : d.start k ρ r = d.start k ρ v) : r = v := by
  have he' := congrArg d.z he
  rw [start,start,arm_start h.first.toTransit,arm_start g.first.toTransit,
    inner_z,inner_z] at he'
  have h₁ := h.first.hρ
  have h₂ := d.guard_pos h.first.hk 0
  have he'' := (height_strict h₁).injective
    (mul_left_cancel₀ h₂.ne' (mul_left_cancel₀ (pow_ne_zero 2 h₁.ne') he'))
  have hh := (div_left_inj₀ (factor_pos h.ready.he.1).ne').mp he''
  have hneg : -r = -v := (action_left h.ready.he.1).injOn
    ⟨neg_lt_neg h.ready.hr.2,neg_nonpos.mpr h.ready.hr.1.le⟩
    ⟨neg_lt_neg g.ready.hr.2,neg_nonpos.mpr g.ready.hr.1.le⟩ (sub_right_inj.mp hh)
  exact neg_inj.mp hneg

namespace Ready

lemma reached_both (h : d.Ready k r) (hp : Tendsto p l (𝓝[>] 0)) (hu : Tendsto u l (𝓝 r)) :
    ∀ᶠ i in l, d.Reached k (-2) (p i) (-(u i)) ∧
      d.Reached k 2 (p i) (d.partner (u i)) :=
  (h.minus.reached (by norm_num) h.negative_sq hp hu.neg).and
    (h.plus.reached (by norm_num) h.positive_sq hp (h.partner_cont.tendsto.comp hu))

lemma approach (h : d.Ready k r) (hp : Tendsto p l (𝓝[>] 0)) (hu : Tendsto u l (𝓝 r)) :
    d.Approach l p (fun i => d.minusT k (p i) (u i)) (fun i => d.plusT k (p i) (u i))
      (fun i => d.minusW k (p i) (u i)) (-(r^2/2)) := by
  have hn := h.minus.seam_minus (by norm_num) hp hu.neg
  have hv := h.plus.seam_plus (by norm_num) hp (h.partner_cont.tendsto.comp hu)
  have hw := h.minus.seamW_limit hp hu.neg
  rw [neg_sq] at hw
  refine ⟨h.hc,neg_neg_of_pos (div_pos (sq_pos_of_pos h.hr.1) (by norm_num)),h.neg,
    (tendsto_nhdsWithin_iff.mp hp).1,hn,hv,hw,?_⟩
  filter_upwards [h.reached_both hp hu,hn.eventually_lt hv (by norm_num)] with i hi hj
  refine ⟨hi.1.hρ,coord_mem _,coord_mem _,hj,?_,?_⟩
  · unfold minusT
    rw [hi.1.rescaled]
    apply (le_div_iff₀ hi.1.pos_height).mpr
    linarith [hi.1.lower]
  · unfold plusT
    rw [hi.2.rescaled]
    apply (div_le_iff₀ hi.2.pos_height).mpr
    linarith [hi.2.lower]

lemma shoot_limit (h : d.Ready k r) (hp : Tendsto p l (𝓝[>] 0)) (hu : Tendsto u l (𝓝 r)) :
    Tendsto (fun i => d.shoot k (p i) (u i)) l (𝓝 (d.target r)) :=
  (h.plus.seamW_limit hp (h.partner_cont.tendsto.comp hu)).sub (h.approach hp hu).endpoint

lemma total_limit [l.IsCountablyGenerated] (h : d.Ready k r) (hp : Tendsto p l (𝓝[>] 0))
    (hu : Tendsto u l (𝓝 r)) :
    Tendsto (fun i => d.total k (p i) (u i)) l (𝓝 (d.logTarget r)) :=
  ((h.minus.integral_limit hp hu.neg).add (h.approach hp hu).integral).sub
    (h.plus.integral_limit hp (h.partner_cont.tendsto.comp hu))

lemma trip (h : d.Ready k r) (hp : Tendsto p l (𝓝[>] 0)) (hu : Tendsto u l (𝓝 r))
    (hready : ∀ᶠ i in l, d.Ready k (u i)) :
    ∀ᶠ i in l, d.Trip k (p i) (u i) := by
  have hh := (h.minus.arm_tracks hp hu.neg).at_time zero_T
  have hz := ((tendsto_nhdsWithin_iff.mp hp).1.pow 2).mul
    (d.eta_limit k hp (tendsto_const_nhds (x := (-2:ℝ)*0)) hh)
  rw [zero_pow (by norm_num : 2 ≠ 0),zero_mul] at hz
  filter_upwards [h.reached_both hp hu,(h.approach hp hu).crossing,
    hz.eventually_lt_const zero_lt_one,hready] with i hi hm hz' hi'
  refine ⟨hi',hi.1,hi.2,hm,?_⟩
  exact ⟨by simp [start,armPoint,innerPoint],by rw [start,armPoint,inner_z]; exact hz'⟩

end Ready

lemma Reached.exit_cont (h : d.Reached k s ρ b) (he : 0 < d.e) (hb : b ∈ Ioo (-1) d.e) :
    ContinuousAt (d.exitHeight k s ρ) b := by
  have hc : Tendsto (fun x => d.core x 0) (𝓝 b) (𝓝 (d.core b 0)) :=
    ((action_deriv he hb).continuousAt.tendsto.const_sub _).div_const _
  have ht := (h.regular.constant_tracks hc).at_time one_T
  exact (height_limit h.hρ tendsto_const_nhds ht).const_mul (d.guard k (s*1))

lemma Reached.seam_cont (h : d.Reached k s ρ b) (he : 0 < d.e) (hb : b ∈ Ioo (-1) d.e) :
    ContinuousAt (d.seam k s ρ) b := by
  have hx := h.exit_cont he hb
  have hn := (mul_pos h.hρ h.pos_height).ne'
  exact coord_cont.continuousAt.comp
    (continuousAt_const.div (continuousAt_const.mul hx) hn)

lemma Reached.label_cont (h : d.Reached k s ρ b) (he : 0 < d.e) (hb : b ∈ Ioo (-1) d.e) :
    ContinuousAt (d.label k s ρ) b := by
  have hx := h.exit_cont he hb
  unfold label seamW
  fun_prop

lemma Trip.shoot_cont (h : d.Trip k ρ r) : ContinuousAt (d.shoot k ρ) r := by
  have ha := (h.first.seam_cont h.ready.he.1 h.ready.minus.at_b.1).tendsto.comp
    (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 r) (𝓝 r)).neg
  have hb := (h.last.seam_cont h.ready.he.1 h.ready.plus.at_b.1).tendsto.comp
    h.ready.partner_cont.tendsto
  have hu := (h.first.label_cont h.ready.he.1 h.ready.minus.at_b.1).tendsto.comp
    (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 r) (𝓝 r)).neg
  have hv := (h.last.label_cont h.ready.he.1 h.ready.plus.at_b.1).tendsto.comp
    h.ready.partner_cont.tendsto
  have hm := h.middle.continuous_tracks (tendsto_const_nhds (x := ρ) (f := 𝓝 r)) ha hb hu
  exact hv.sub (hm.at_time one_T)


end I41.Lower.Plan
