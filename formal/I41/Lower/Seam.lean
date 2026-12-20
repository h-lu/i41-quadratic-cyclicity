module

public import I41.Lower.OuterPhysical

@[expose] public section

/-! Exact equality of the two chart points on the chosen branch, with
non-vanishing height and limiting signed displacement. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Lower
open Line

def seamX (s ρ w : ℝ) := s/(ρ*w)
def seamT (s ρ w : ℝ) := coord (seamX s ρ w)
def seamW (s ρ w : ℝ) := w-(s^2+ρ^2*w^2)/2

lemma seam_Q {ρ s w : ℝ} (hρ : 0 < ρ) (hw : 0 < w) (hs : w < s^2) :
    Q ρ (ρ*seamX s ρ w) (seamW s ρ w) = ρ^2*w+s^2/w := by
  have h : 0 ≤ ρ^2*w+s^2/w-1 := by
    have hh := (lt_div_iff₀ hw).mpr (by simpa using hs : 1*w < s^2)
    nlinarith [mul_nonneg (sq_nonneg ρ) hw.le]
  have he : rad ρ (ρ*seamX s ρ w) (seamW s ρ w) = (ρ^2*w+s^2/w-1)^2 := by
    unfold rad K seamX seamW
    field_simp
    ring
  rw [Q,he,sqrt_sq h]
  ring

lemma seam_Z {ρ s w : ℝ} (hρ : 0 < ρ) (hw : 0 < w) (hs : w < s^2) :
    Z ρ (seamT s ρ w) (ρ*X (seamT s ρ w)) (seamW s ρ w) = ρ^2*w := by
  rw [Z,seamT,A_eq (coord_mem _)]
  simp only [X_coord,seam_Q hρ hw hs]
  unfold seamX
  field_simp

lemma seam_point (d : Plan) {ρ s w : ℝ} (hρ : 0 < ρ) (hw : 0 < w) (hs : w < s^2) :
    d.outerPoint ρ (seamT s ρ w) (seamW s ρ w) = d.innerPoint ρ s w := by
  rw [Plan.outerPoint,seam_Z hρ hw hs]
  simp [seamT,seamX,Plan.innerPoint]

namespace Plan

def exitHeight (d : Plan) (k s ρ b : ℝ) := d.armHeight k s ρ b 1
def seam (d : Plan) (k s ρ b : ℝ) := seamT s ρ (d.exitHeight k s ρ b)
def label (d : Plan) (k s ρ b : ℝ) := seamW s ρ (d.exitHeight k s ρ b)

structure Reached (d : Plan) (k s ρ b : ℝ) : Prop extends Transit d k s ρ b where
  hk : 0 < k
  hρ : 0 < ρ
  hs : s ≠ 0
  lower : 1 < d.exitHeight k s ρ b
  upper : d.exitHeight k s ρ b < s^2

variable {d : Plan} {k s ρ b : ℝ} {α : Type*} {l : Filter α} {r f : α → ℝ}

lemma Reached.pos_height (h : d.Reached k s ρ b) : 0 < d.exitHeight k s ρ b :=
  zero_lt_one.trans h.lower

lemma Reached.match_end (h : d.Reached k s ρ b) :
    d.outerPoint ρ (d.seam k s ρ b) (d.label k s ρ b) = d.armPoint k s ρ b 1 := by
  rw [seam,label,seam_point d h.hρ h.pos_height h.upper,armPoint,mul_one]
  rfl

lemma Reached.end_not_mark (h : d.Reached k s ρ b) : d.armPoint k s ρ b 1 ∉ d.mark :=
  h.toTransit.avoids h.hk h.hρ h.hs zero_lt_one

lemma Reached.rescaled (h : d.Reached k s ρ b) :
    ρ*X (d.seam k s ρ b) = s / d.exitHeight k s ρ b := by
  rw [seam,seamT,X_coord,seamX]
  have := h.hρ
  field_simp

lemma Leg.height_between (_h : d.Leg k s b) (hs : s^2 = 4) (hb : b^2 < 1) :
    (s^2-b^2)/2 ∈ Ioo 1 (s^2) := by
  constructor <;> linarith [sq_nonneg b]

lemma Leg.reached (h : d.Leg k s b) (hs : s^2 = 4) (hb : b^2 < 1)
    (hr : Tendsto r l (𝓝[>] 0)) (hf : Tendsto f l (𝓝 b)) :
    ∀ᶠ i in l, d.Reached k s (r i) (f i) := by
  filter_upwards [h.transit hr hf,(tendsto_nhdsWithin_iff.mp hr).2,
    (h.height_end hr hf).eventually (isOpen_Ioo.mem_nhds (h.height_between hs hb))]
    with i hi hp hh
  exact ⟨hi,h.hk,hp,h.hs,hh.1,hh.2⟩

lemma Leg.seamW_limit (h : d.Leg k s b) (hr : Tendsto r l (𝓝[>] 0)) (hf : Tendsto f l (𝓝 b)) :
    Tendsto (fun i => d.label k s (r i) (f i)) l (𝓝 (-(b^2/2))) := by
  have ht := h.height_end hr hf
  have hz := (tendsto_nhdsWithin_iff.mp hr).1
  have he := ht.sub (((((hz.pow 2).mul (ht.pow 2))).const_add (s^2)).div_const 2)
  simp only [zero_pow (by norm_num : 2 ≠ 0),zero_mul,add_zero] at he
  rw [show (s^2-b^2)/2 - s^2/2 = -(b^2/2) by ring] at he
  exact he

lemma Leg.positive_height (h : d.Leg k s b) : 0 < (s^2-b^2)/2 := by
  have hh := h.profile_end
  rw [← hh,h.late h.hit.2.le]
  exact mul_pos (d.guard_pos h.hk _) (lt_max_of_lt_left (h.tail_pos h.hit.2))

lemma Leg.exit_scale (h : d.Leg k s b) (hr : Tendsto r l (𝓝[>] 0))
    (hf : Tendsto f l (𝓝 b)) :
    Tendsto (fun i => r i*d.exitHeight k s (r i) (f i)) l (𝓝[>] 0) := by
  obtain ⟨hr₀,hp⟩ := tendsto_nhdsWithin_iff.mp hr
  have ht := h.height_end hr hf
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [zero_mul,exitHeight] using hr₀.mul ht
  filter_upwards [hp,ht.eventually_const_lt h.positive_height] with i h₁ h₂
  exact mul_pos h₁ h₂

lemma Leg.seam_minus (h : d.Leg k s b) (hs : s < 0) (hr : Tendsto r l (𝓝[>] 0))
    (hf : Tendsto f l (𝓝 b)) : Tendsto (fun i => d.seam k s (r i) (f i)) l (𝓝 (-1)) := by
  apply coord_bot.comp (f := fun i => seamX s (r i) (d.exitHeight k s (r i) (f i)))
  obtain ⟨h₀,hp⟩ := tendsto_nhdsWithin_iff.mp (h.exit_scale hr hf)
  apply tendsto_atBot.mpr
  intro x
  have hx := h₀.const_mul x
  rw [mul_zero] at hx
  filter_upwards [hp,hx.eventually_const_lt hs] with i hi hj
  exact (div_le_iff₀ hi).mpr hj.le

lemma Leg.seam_plus (h : d.Leg k s b) (hs : 0 < s) (hr : Tendsto r l (𝓝[>] 0))
    (hf : Tendsto f l (𝓝 b)) : Tendsto (fun i => d.seam k s (r i) (f i)) l (𝓝 1) := by
  apply coord_top.comp (f := fun i => seamX s (r i) (d.exitHeight k s (r i) (f i)))
  obtain ⟨h₀,hp⟩ := tendsto_nhdsWithin_iff.mp (h.exit_scale hr hf)
  apply tendsto_atTop.mpr
  intro x
  have hx := h₀.const_mul x
  rw [mul_zero] at hx
  filter_upwards [hp,hx.eventually_lt_const hs] with i hi hj
  exact (le_div_iff₀ hi).mpr hj.le

end Plan
end I41.Lower
