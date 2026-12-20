module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
Section 6.1. An exact primitive of the cubic action, with a positive
constant factor to clear the partial fraction denominators.
-/
noncomputable section
open Set Real Filter Topology
namespace I41.Lower

def cubic (e x : ℝ) : ℝ := (1+x)*(e-x)*(3/2*e-x)
def factor (e : ℝ) : ℝ := (1+e)*(1+3/2*e)
def action (e x : ℝ) : ℝ :=
  -log (1+x) - (2+3*e)*log (e-x) + (3+3*e)*log (3/2*e-x)
def rate (e x : ℝ) : ℝ := x / cubic e x

lemma cubic_pos {e x : ℝ} (he : 0 < e) (hx : x ∈ Ioo (-1) e) : 0 < cubic e x := by
  have h₁ : 0 < 1+x := by linarith [hx.1]
  have h₂ : 0 < e-x := sub_pos.mpr hx.2
  have h₃ : 0 < 3/2*e-x := by linarith [hx.2]
  unfold cubic
  positivity

lemma factor_pos {e : ℝ} (he : 0 < e) : 0 < factor e := by unfold factor; positivity

lemma action_deriv {e x : ℝ} (he : 0 < e) (hx : x ∈ Ioo (-1) e) :
    HasDerivAt (action e) (factor e * rate e x) x := by
  have h₁ : 0 < 1+x := by linarith [hx.1]
  have h₂ : 0 < e-x := sub_pos.mpr hx.2
  have h₃ : 0 < 3/2*e-x := by linarith [hx.2]
  have d₁ := ((hasDerivAt_id' x).const_add 1).log h₁.ne'
  have d₂ := ((hasDerivAt_id' x).const_sub e).log h₂.ne'
  have d₃ := ((hasDerivAt_id' x).const_sub (3/2*e)).log h₃.ne'
  apply ((d₁.neg.sub (d₂.const_mul (2+3*e))).add (d₃.const_mul (3+3*e))).congr_deriv
  unfold factor rate cubic
  generalize hd : 3/2*e-x = d
  have hdn : d ≠ 0 := by linarith
  field_simp
  rw [←hd]
  ring

lemma action_cont {e : ℝ} (he : 0 < e) :
    ContinuousOn (action e) (Ioo (-1) e) :=
  fun _ hx => (action_deriv he hx).continuousAt.continuousWithinAt

lemma action_right {e : ℝ} (he : 0 < e) : StrictMonoOn (action e) (Ioo 0 e) := by
  have sub : Ioo (0 : ℝ) e ⊆ Ioo (-1) e := Ioo_subset_Ioo (by norm_num) le_rfl
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ((action_cont he).mono sub) ?_
  intro x hx
  have hm := interior_subset hx
  rw [(action_deriv he (sub hm)).deriv]
  exact mul_pos (factor_pos he) (div_pos hm.1 (cubic_pos he (sub hm)))

lemma action_left {e : ℝ} (he : 0 < e) : StrictAntiOn (action e) (Ioc (-1) 0) := by
  have sub : Ioc (-1 : ℝ) 0 ⊆ Ioo (-1) e := fun _ h => ⟨h.1,h.2.trans_lt he⟩
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) ((action_cont he).mono sub) ?_
  intro x hx
  have hm := interior_subset hx
  rw [interior_Ioc] at hx
  rw [(action_deriv he (sub hm)).deriv]
  exact mul_neg_of_pos_of_neg (factor_pos he)
    (div_neg_of_neg_of_pos hx.2 (cubic_pos he (sub hm)))

lemma action_zero_lt {e : ℝ} (he : 0 < e) {x : ℝ} (hx : x ∈ Ioo (-1) 0) :
    action e 0 < action e x :=
  action_left he (Ioo_subset_Ioc_self hx) ⟨by norm_num,le_rfl⟩ hx.2

/-- Equation (6.2), as an equality of actual interval integrals. -/
lemma action_integral {e x : ℝ} (he : 0 < e) (hx : x ∈ Ioo (-1) e) :
    factor e * (∫ s in (0 : ℝ)..x, rate e s) = action e x - action e 0 := by
  have hs : uIcc (0 : ℝ) x ⊆ Ioo (-1) e :=
    (ordConnected_Ioo.uIcc_subset ⟨by norm_num, he⟩ hx)
  have hc : ContinuousOn (rate e) (uIcc 0 x) :=
    continuousOn_id.div (show ContinuousOn (cubic e) _ by unfold cubic; fun_prop)
      (fun _ h => (cubic_pos he (hs h)).ne')
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s h => action_deriv he (hs h))
    (continuousOn_const.mul hc).intervalIntegrable

lemma pairing_iff {e u r : ℝ} (he : 0 < e) (hu : u ∈ Ioo 0 e) (hr : r ∈ Ioo 0 1) :
    action e u = action e (-r) ↔
      (∫ s in (0 : ℝ)..u, rate e s) = ∫ s in (0 : ℝ)..r, s / cubic e (-s) := by
  have hu' : u ∈ Ioo (-1) e := ⟨by linarith [hu.1],hu.2⟩
  have hr' : -r ∈ Ioo (-1) e := ⟨by linarith [hr.2],by linarith [hr.1]⟩
  have hneg : (∫ s in (0 : ℝ)..r, s / cubic e (-s)) = ∫ s in (0 : ℝ)..(-r), rate e s := by
    rw [← show (fun s => -(rate e (-s))) = (fun s => s / cubic e (-s)) by
      ext; simp [rate,neg_div]]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg, neg_zero,
      intervalIntegral.integral_symm, neg_neg]
  rw [hneg]
  conv_rhs =>
    rw [← mul_right_inj' (factor_pos he).ne', action_integral he hu',
      action_integral he hr', sub_left_inj]

lemma action_blowup {e : ℝ} (he : 0 < e) :
    Tendsto (action e) (𝓝[<] e) atTop := by
  have ht : Tendsto (fun u : ℝ => e-u) (𝓝[<] e) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using ((tendsto_const_nhds (x := e)).sub
        (tendsto_nhdsWithin_of_tendsto_nhds (s := Iio e) (tendsto_id (α := ℝ) (x := 𝓝 e))))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (show 0 < e-x from sub_pos.mpr (show x < e from hx))
  have hlog := Real.tendsto_log_nhdsGT_zero.comp ht
  have hg : ContinuousAt
      (fun x : ℝ => -log (1+x) + (3+3*e)*log (3/2*e-x)) e := by
    fun_prop (disch := linarith)
  have hu := (hlog.const_mul_atBot_of_neg (show -(2+3*e) < 0 by linarith)).atTop_add
    (hg.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio e)))
  refine hu.congr' (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply,action]
  ring

lemma exists_pair {e r : ℝ} (he : 0 < e) (hr : r ∈ Ioo 0 1) :
    ∃! u, u ∈ Ioo 0 e ∧ action e u = action e (-r) := by
  have hl := action_zero_lt he (show -r ∈ Ioo (-1) 0 by
    constructor <;> linarith [hr.1,hr.2])
  obtain ⟨s,h₀,h₁,h₂⟩ := ((eventually_gt_nhds he).filter_mono
    (nhdsWithin_le_nhds (s := Iio e)) |>.and
    ((show ∀ᶠ t in 𝓝[<] e, t < e from self_mem_nhdsWithin).and
      ((action_blowup he).eventually (eventually_gt_atTop (action e (-r)))))).exists
  have hc := (action_cont he).mono (show Icc 0 s ⊆ Ioo (-1) e from
    fun _ hp => ⟨lt_of_lt_of_le (by norm_num) hp.1, hp.2.trans_lt h₁⟩)
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc h₀.le hc ⟨hl.le,h₂.le⟩
  have hum : u ∈ Ioo 0 e :=
    ⟨hu.1.lt_of_ne (fun hz => hl.ne (hz.symm ▸ hu')), hu.2.trans_lt h₁⟩
  exact ⟨u,⟨hum,hu'⟩,fun v hv =>
    (action_right he).injOn hv.1 hum (hv.2.trans hu'.symm)⟩

def entry (e r : ℝ) : ℝ := Classical.epsilon (fun u => u ∈ Ioo 0 e ∧ action e u = action e (-r))

lemma entry_spec {e r : ℝ} (he : 0 < e) (hr : r ∈ Ioo 0 1) :
    entry e r ∈ Ioo 0 e ∧ action e (entry e r) = action e (-r) :=
  Classical.epsilon_spec (exists_pair he hr).exists

lemma entry_mono {e : ℝ} (he : 0 < e) : StrictMonoOn (entry e) (Ioo 0 1) := by
  intro r hr s hs hrs
  have a := entry_spec he hr
  have b := entry_spec he hs
  rw [← (action_right he).lt_iff_lt a.1 b.1, a.2,b.2]
  apply action_left he _ _ (neg_lt_neg hrs)
  · constructor <;> linarith [hs.1,hs.2]
  · constructor <;> linarith [hr.1,hr.2]

lemma entry_cont {e r : ℝ} (he : 0 < e) (hr : r ∈ Ioo 0 1) : ContinuousAt (entry e) r := by
  have a := entry_spec he hr
  have hrc : ContinuousAt (fun s => action e (-s)) r :=
    (action_deriv he (show -r ∈ Ioo (-1) e by
      constructor <;> linarith [hr.1,hr.2])).continuousAt.comp (f := fun s : ℝ => -s)
        continuousAt_id.neg
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨w,hw,hw'⟩ := exists_between (max_lt hy a.1.1)
    have hwm : w ∈ Ioo 0 e := ⟨(max_lt_iff.mp hw).2,hw'.trans a.1.2⟩
    have hh := (action_right he hwm a.1 hw').trans_eq a.2
    filter_upwards [hrc.eventually (lt_mem_nhds hh), isOpen_Ioo.mem_nhds hr] with s h₁ h₂
    have b := entry_spec he h₂
    exact (max_lt_iff.mp hw).1.trans
      (((action_right he).lt_iff_lt hwm b.1).mp (h₁.trans_eq b.2.symm))
  · intro y hy
    obtain ⟨w,hw,hw'⟩ := exists_between (lt_min hy a.1.2)
    have hwm : w ∈ Ioo 0 e := ⟨a.1.1.trans hw,(lt_min_iff.mp hw').2⟩
    have hh := a.2.symm.trans_lt (action_right he a.1 hwm hw)
    filter_upwards [hrc.eventually (gt_mem_nhds hh), isOpen_Ioo.mem_nhds hr] with s h₁ h₂
    have b := entry_spec he h₂
    exact (((action_right he).lt_iff_lt b.1 hwm).mp
      (b.2.trans_lt h₁)).trans (lt_min_iff.mp hw').1

end I41.Lower
