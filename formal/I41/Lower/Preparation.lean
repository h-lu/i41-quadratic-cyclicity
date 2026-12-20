module

public import I41.Lower.Seam

@[expose] public section

/-! One choice of coefficients and one height change for every shooting
parameter in the three fixed windows. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Lower

abbrev band := Icc (1/10:ℝ) (999/1000)

lemma band_in {r : ℝ} (hr : r ∈ band) : r ∈ Ioo (0:ℝ) 1 :=
  ⟨by linarith [hr.1],by linarith [hr.2]⟩

lemma window_band (i : Fin 3) : Icc (left i) (right i) ⊆ band := by
  fin_cases i <;> apply Icc_subset_Icc <;> norm_num [left,right]

namespace Plan

def partner (d : Plan) (r : ℝ) := entry d.e r
def target (d : Plan) (r : ℝ) := -(d.partner r ^ 2 / 2) - d.transfer (-(r^2/2))
def logTarget (d : Plan) (r : ℝ) :=
  log (d.P (-r)) - log (d.P 0) + d.logGain -
    (log (d.P (d.partner r))-log (d.P 0))

structure Ready (d : Plan) (k r : ℝ) : Prop where
  hc : 1 < d.c
  he : d.e ∈ Ioo (0:ℝ) 1
  hr : r ∈ Ioo (0:ℝ) 1
  neg : d.transfer (-(r^2/2)) < 0
  minus : d.Leg k (-2) (-r)
  plus : d.Leg k 2 (d.partner r)

variable {d : Plan} {k r : ℝ}

lemma Ready.partner_in (h : d.Ready k r) : d.partner r ∈ Ioo (0:ℝ) 1 := by
  have hh := (entry_spec h.he.1 h.hr).1
  exact ⟨hh.1,hh.2.trans h.he.2⟩

lemma Ready.partner_cont (h : d.Ready k r) : ContinuousAt d.partner r :=
  entry_cont h.he.1 h.hr

lemma Ready.core_same (h : d.Ready k r) : d.core (d.partner r) 0 = d.core (-r) 0 := by
  rw [core,partner,(entry_spec h.he.1 h.hr).2]
  rfl

lemma Ready.negative_sq (h : d.Ready k r) : (-r)^2 < 1 := by nlinarith [h.hr.1,h.hr.2]
lemma Ready.positive_sq (h : d.Ready k r) : d.partner r ^ 2 < 1 := by
  nlinarith [h.partner_in.1,h.partner_in.2]

lemma prepare (hc : 1 < d.c) (he : d.e ∈ Ioo (0:ℝ) 1)
    (hn : ∀ r ∈ band, d.transfer (-(r^2/2)) < 0) :
    ∃ k > 0, ∀ r ∈ band, d.Ready k r := by
  let b : ℝ := 999/1000
  have hb : b ∈ Ioo (0:ℝ) 1 := by norm_num [b]
  have hu := (entry_spec he.1 hb).1
  let K := Icc (-b) (d.partner b)
  have h₀ : (0:ℝ) ∈ K := ⟨neg_nonpos.mpr hb.1.le,hu.1.le⟩
  have hs : K ⊆ Ioo (-1) d.e := fun _ ht => ⟨(neg_lt_neg hb.2).trans_le ht.1,ht.2.trans_lt hu.2⟩
  have hP : ContinuousOn d.P K := fun t _ => (d.P_deriv t).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0,h₀⟩ hP
  have hp : 0 < d.P x := cubic_pos he.1 (hs hx)
  have hk := half_pos hp
  have safe : ∀ t ∈ K, t ∈ Ioo (-1) d.e ∧ d.P x/2 < d.P t :=
    fun t ht => ⟨hs ht,(half_lt_self hp).trans_le (hmin ht)⟩
  refine ⟨d.P x/2,hk,fun r hr => ⟨hc,he,band_in hr,hn _ hr,?_,?_⟩⟩
  · have hr' := band_in hr
    refine ⟨he.1,hk,by norm_num,⟨by linarith [hr'.1],by linarith [hr'.2]⟩,fun t ht => safe _ ?_⟩
    have hrb : r ≤ b := hr.2
    exact ⟨by linarith [ht.2],by linarith [ht.1,h₀.2]⟩
  · have hu' : d.partner r ∈ Ioo 0 d.e := (entry_spec he.1 (band_in hr)).1
    have hle : d.partner r ≤ d.partner b :=
      (entry_mono he.1).monotoneOn (band_in hr) hb hr.2
    refine ⟨he.1,hk,by norm_num,⟨by linarith [hu'.1],by linarith [hu'.2,he.2]⟩,fun t ht => safe _ ?_⟩
    exact ⟨by linarith [ht.1,h₀.1],by linarith [ht.2]⟩

end Plan

lemma gain_eq {h : ℝ} (hm : multiplier h ∈ Ioo (0:ℝ) 1) :
    exp (tuned h).logGain = multiplier h := by
  rw [Plan.logGain,tuned_log hm,exp_log hm.1]

lemma transfer_eq {h : ℝ} (hm : multiplier h ∈ Ioo (0:ℝ) 1) (b : ℝ) :
    (tuned h).transfer b = -offset h + multiplier h * b := by
  rw [Plan.transfer,gain_eq hm,← tuned_offset hm]
  ring

lemma target_eq {h : ℝ} (hm : multiplier h ∈ Ioo (0:ℝ) 1) (r : ℝ) :
    (tuned h).target r = model h r := by
  rw [Plan.target,transfer_eq hm]
  unfold model modelAt Plan.partner
  change -(entry (h^2) r ^ 2 / 2) - (-offset h+multiplier h * -(r^2/2)) = _
  ring

lemma logTarget_ne {h k r : ℝ} (hh : 0 < h) (hm : multiplier h ∈ Ioo (0:ℝ) 1)
    (hp : (tuned h).Ready k r) (hd : deriv (scaled h) r ≠ 0) :
    (tuned h).logTarget r ≠ 0 := by
  have h₁ := hp.minus.hk.trans hp.minus.at_b.2
  have h₂ := hp.plus.hk.trans hp.plus.at_b.2
  intro he
  unfold Plan.logTarget at he
  have hlog : (tuned h).logGain + log ((tuned h).P (-r)) =
      log ((tuned h).P ((tuned h).partner r)) := by linarith
  have hmul := congrArg exp hlog
  rw [exp_add,gain_eq hm,exp_log h₁,exp_log h₂] at hmul
  have hf : cubic (h^2) (entry (h^2) r) / cubic (h^2) (-r) = 2*h^5 :=
    (div_eq_iff h₁.ne').mpr hmul.symm
  apply hd
  change deriv (fun x => model h x / h^5) r = 0
  rw [((model_deriv hh hp.hr).div_const (h^5)).deriv,hf]
  ring

structure Chosen (h k : ℝ) : Prop where
  hh : 0 < h
  hm : multiplier h ∈ Ioo (0:ℝ) 1
  hk : 0 < k
  ready : ∀ r ∈ band, (tuned h).Ready k r
  brackets : Brackets (scaled h)
  slopes : Separated (scaled h)

lemma choose_common : ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ k, Chosen h k := by
  filter_upwards [multiplier_small,model_brackets,model_separated,
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4)] with h hm hb hs hh
  have h₁ := hh.1
  have he : (tuned h).e ∈ Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos h₁,
    show h^2 < 1 by nlinarith [hh.2]⟩
  have hk : 0 < offset h := by
    unfold offset
    rw [show h^4/2-101/100*h^5 = h^4*(1/2-101/100*h) by ring]
    exact mul_pos (by positivity) (by linarith [hh.2])
  have hn : ∀ r ∈ band, (tuned h).transfer (-(r^2/2)) < 0 := by
    intro r _
    rw [transfer_eq hm]
    exact add_neg_of_neg_of_nonpos (neg_neg_of_pos hk)
      (mul_nonpos_of_nonneg_of_nonpos hm.1.le (neg_nonpos.mpr (by positivity)))
  obtain ⟨k,hk',hready⟩ := Plan.prepare (tuned_c_gt hm) he hn
  exact ⟨k,h₁,hm,hk',hready,hb,hs⟩

end I41.Lower
