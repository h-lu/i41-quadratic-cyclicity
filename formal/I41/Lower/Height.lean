module

public import I41.Lower.Tracking
public import I41.Lower.Family

@[expose] public section

/-!
A height coordinate resolving both exponentially small and ordinary heights.
For ρ > 0 it is a genuine change of variables on the entire real line.
-/
noncomputable section
open Set Filter Topology Real

namespace I41.Lower

def liftHeight (ρ x : ℝ) := x + ρ*log x

lemma liftHeight_strict {ρ : ℝ} (hρ : 0 < ρ) :
    StrictMonoOn (liftHeight ρ) (Ioi 0) := by
  intro x hx y hy hxy
  exact add_lt_add hxy (mul_lt_mul_of_pos_left (strictMonoOn_log hx hy hxy) hρ)

lemma liftHeight_lt {ρ x y : ℝ} (hρ : 0 < ρ) (hx : 0 < x) (hy : 0 < y) :
    liftHeight ρ x < liftHeight ρ y ↔ x < y :=
  (liftHeight_strict hρ).lt_iff_lt hx hy

lemma liftHeight_surj {ρ : ℝ} (hρ : 0 < ρ) (y : ℝ) :
    ∃ x > 0, liftHeight ρ x = y := by
  let f := fun z : ℝ => exp z + ρ*z
  have hc : Continuous f := by unfold f; fun_prop
  have hl : f (min 0 ((y-1)/ρ)) ≤ y := by
    have h₁ := exp_le_one_iff.mpr (min_le_left 0 ((y-1)/ρ))
    have h₂ := (le_div_iff₀ hρ).mp (min_le_right 0 ((y-1)/ρ))
    unfold f
    linarith
  have hr : y ≤ f (y/ρ) := by
    unfold f
    rw [mul_div_cancel₀ _ hρ.ne']
    exact le_add_of_nonneg_left (exp_pos _).le
  obtain ⟨t,ht⟩ := intermediate_value_univ _ _ hc (show y ∈ Icc _ _ from ⟨hl,hr⟩)
  exact ⟨exp t,exp_pos _,by rw [liftHeight,log_exp]; exact ht⟩

def height (ρ y : ℝ) :=
  if h : 0 < ρ then (liftHeight_surj h y).choose else max y 0

lemma height_spec {ρ : ℝ} (hρ : 0 < ρ) (y : ℝ) :
    0 < height ρ y ∧ liftHeight ρ (height ρ y) = y := by
  unfold height
  rw [dite_eq_left hρ]
  exact (liftHeight_surj hρ y).choose_spec

lemma height_strict {ρ : ℝ} (hρ : 0 < ρ) : StrictMono (height ρ) := by
  intro x y hxy
  rw [← liftHeight_lt hρ (height_spec hρ x).1 (height_spec hρ y).1,
    (height_spec hρ x).2,(height_spec hρ y).2]
  exact hxy

lemma height_lower {ρ : ℝ} (hρ : 0 < ρ) (y : ℝ) :
    max y 0 / (1+ρ) ≤ height ρ y := by
  obtain ⟨hp,he⟩ := height_spec hρ y
  unfold liftHeight at he
  apply (div_le_iff₀ (by positivity : 0 < 1+ρ)).mpr
  exact max_le (by nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) hρ.le])
    (by positivity)

variable {α : Type*} {l : Filter α} {r y : α → ℝ} {z : ℝ}

theorem height_zero (hr : Tendsto r l (𝓝[>] 0)) (hy : Tendsto y l (𝓝 z)) :
    Tendsto (fun i => height (r i) (y i)) l (𝓝 (max z 0)) := by
  have hr₀ := tendsto_nhdsWithin_iff.mp hr
  have hp : ∀ᶠ i in l, 0 < r i := hr₀.2
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · have h := (hy.max (tendsto_const_nhds (x := (0:ℝ)))).div
      (hr₀.1.const_add 1) (by norm_num)
    simp only [add_zero,div_one] at h
    filter_upwards [hp,h.eventually (Ioi_mem_nhds ha)] with i hi hj
    exact lt_of_lt_of_le hj (height_lower hi _)
  · have hb₀ := (le_max_right z 0).trans_lt hb
    have h := (hr₀.1.mul_const (log b)).const_add b
    simp only [zero_mul,add_zero] at h
    filter_upwards [hp,hy.eventually_lt h ((le_max_left z 0).trans_lt hb)] with i hi hj
    apply (liftHeight_lt hi (height_spec hi _).1 hb₀).mp
    rwa [(height_spec hi _).2]

theorem height_limit {ρ : ℝ} (hρ : 0 < ρ) (hr : Tendsto r l (𝓝 ρ)) (hy : Tendsto y l (𝓝 z)) :
    Tendsto (fun i => height (r i) (y i)) l (𝓝 (height ρ z)) := by
  have hp := hr.eventually (Ioi_mem_nhds hρ)
  obtain ⟨hz,he⟩ := height_spec hρ z
  have hc : ∀ b, Tendsto (fun i => liftHeight (r i) b) l (𝓝 (liftHeight ρ b)) :=
    fun b => (hr.mul_const (log b)).const_add b
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · by_cases hn : 0 < a
    · have hl := (liftHeight_lt hρ hn hz).mpr ha
      rw [he] at hl
      filter_upwards [hp,(hc a).eventually_lt hy hl] with i hi hj
      apply (liftHeight_lt hi hn (height_spec hi _).1).mp
      rwa [(height_spec hi _).2]
    · exact hp.mono fun i hi => lt_of_le_of_lt (not_lt.mp hn) (height_spec hi _).1
  · have hn := hz.trans hb
    have hl := (liftHeight_lt hρ hz hn).mpr hb
    rw [he] at hl
    filter_upwards [hp,hy.eventually_lt (hc b) hl] with i hi hj
    apply (liftHeight_lt hi (height_spec hi _).1 hn).mp
    rwa [(height_spec hi _).2]

lemma height_cont {ρ : ℝ} (hρ : 0 < ρ) : Continuous (height ρ) :=
  continuous_iff_continuousAt.mpr fun _ => height_limit hρ tendsto_const_nhds tendsto_id

lemma height_deriv {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    HasDerivAt (height ρ) (height ρ t / (height ρ t + ρ)) t := by
  have hp := (height_spec hρ t).1
  have hd := hasDerivAt_id' (height ρ t)
  have hf : HasDerivAt (liftHeight ρ) (1+ρ*(1/height ρ t)) (height ρ t) :=
    hd.add ((hd.log hp.ne').const_mul ρ)
  have he : liftHeight ρ ∘ height ρ =ᶠ[𝓝 t] (fun x => x) :=
    Eventually.of_forall fun _ => (height_spec hρ _).2
  apply (HasDerivAt.of_comp_left (height_cont hρ).continuousAt hf (hasDerivAt_id' t)
    (by positivity) he).congr_deriv
  field_simp

lemma height_smooth {ρ : ℝ} (hρ : 0 < ρ) : ContDiff ℝ 1 (height ρ) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (height_deriv hρ x).differentiableAt,?_⟩
  rw [show deriv (height ρ) = fun t => height ρ t / (height ρ t + ρ) from
    funext fun t => (height_deriv hρ t).deriv]
  exact (height_cont hρ).div ((height_cont hρ).add continuous_const)
    (fun t => (add_pos (height_spec hρ t).1 hρ).ne')


lemma ramp_deriv {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max t 0)^n) ((n:ℝ)*(max x 0)^(n-1)) x := by
  have hp : n ≠ 0 := by omega
  have hq : n-1 ≠ 0 := by omega
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [max_eq_right h.le,zero_pow hq,mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with t ht
    rw [max_eq_right (le_of_lt ht),zero_pow hp]
  · rw [max_self,zero_pow hq,mul_zero]
    have h₁ : HasDerivWithinAt (fun t : ℝ => (max t 0)^n) 0 (Iic 0) 0 := by
      apply (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr
      · intro t ht
        rw [max_eq_right ht,zero_pow hp]
      · rw [max_self,zero_pow hp]
    have h₂ : HasDerivWithinAt (fun t : ℝ => (max t 0)^n) 0 (Ici 0) 0 := by
      have he : HasDerivAt (fun t : ℝ => t^n) 0 0 := by
        simpa [zero_pow hq] using! (hasDerivAt_id' (0:ℝ)).pow n
      exact he.hasDerivWithinAt.congr (fun t ht => by rw [max_eq_left ht]) (by rw [max_self])
    exact (h₁.union h₂).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · rw [max_eq_left h.le]
    have he : HasDerivAt (fun t : ℝ => t^n) ((n:ℝ)*x^(n-1)) x := by
      simpa using! (hasDerivAt_id' x).pow n
    apply he.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with t ht
    exact congrArg (·^n) (max_eq_left (le_of_lt ht))

lemma ramp_smooth {n : ℕ} (hn : 2 ≤ n) : ContDiff ℝ 1 (fun t : ℝ => (max t 0)^n) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (ramp_deriv hn t).differentiableAt,?_⟩
  rw [show deriv (fun t : ℝ => (max t 0)^n) = fun t => (n:ℝ)*(max t 0)^(n-1) from
    funext fun t => (ramp_deriv hn t).deriv]
  fun_prop

namespace Plan

def guard (d : Plan) (k x : ℝ) := d.P x + (max (k-d.P x) 0)^3 / k^2
def guard' (d : Plan) (k x : ℝ) := d.P' x - 3*(max (k-d.P x) 0)^2*d.P' x / k^2

lemma guard_pos (d : Plan) {k : ℝ} (hk : 0 < k) (x : ℝ) : 0 < d.guard k x := by
  unfold guard
  by_cases h : 0 < d.P x
  · positivity
  have hn := not_lt.mp h
  rw [max_eq_left (by linarith : 0 ≤ k-d.P x)]
  have h₁ : k^2 ≤ (k-d.P x)^2 := by nlinarith
  have h₂ : k-d.P x ≤ (k-d.P x)^3 / k^2 := by
    rw [le_div_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_left h₁ (show 0 ≤ k-d.P x by linarith) using 1
    ring
  linarith

lemma guard_eq {d : Plan} {k x : ℝ} (h : k ≤ d.P x) : d.guard k x = d.P x := by
  simp [guard, max_eq_right (sub_nonpos.mpr h)]

lemma guard'_eq {d : Plan} {k x : ℝ} (h : k ≤ d.P x) : d.guard' k x = d.P' x := by
  simp [guard', max_eq_right (sub_nonpos.mpr h)]

lemma guard_deriv (d : Plan) (k x : ℝ) : HasDerivAt (d.guard k) (d.guard' k x) x := by
  have h := d.P_deriv x
  have hr := (ramp_deriv (by norm_num : 2 ≤ 3) (k-d.P x)).comp x (h.const_sub k)
  apply (h.add (hr.div_const (k^2))).congr_deriv
  unfold guard'
  norm_num
  ring

lemma guard_smooth (d : Plan) (k : ℝ) : ContDiff ℝ 1 (d.guard k) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (d.guard_deriv k t).differentiableAt,?_⟩
  rw [show deriv (d.guard k) = d.guard' k from funext fun t => (d.guard_deriv k t).deriv]
  unfold guard' P' P cubic
  fun_prop

lemma guard'_smooth (d : Plan) (k : ℝ) : ContDiff ℝ 1 (d.guard' k) := by
  have h : ContDiff ℝ 1 d.P' := by unfold P'; fun_prop
  have ht : ContDiff ℝ 1 (fun x => k-d.P x) := by unfold P cubic; fun_prop
  exact h.sub (((contDiff_const.mul ((ramp_smooth (by norm_num : 2 ≤ 2)).comp ht)).mul h).div_const _)

end Plan


end I41.Lower
