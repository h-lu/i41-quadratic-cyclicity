module

public import I41.Lower.Tracking

@[expose] public section

/-! A compact time coordinate on the affine line with a vanishing weight at
both endpoints. -/
noncomputable section
open Set Filter Topology Real Function

namespace I41.Lower.Line
abbrev openI := Ioo (-1:ℝ) 1
abbrev closedI := Icc (-1:ℝ) 1
def a (t : ℝ) := 1-t^2
def H (t : ℝ) := a t ^ 4 + t^2
def X (t : ℝ) := t/(a t)^2
def X' (t : ℝ) := (1+3*t^2)/(a t)^3
def A (t : ℝ) := (a t)^4 / H t
def B (t : ℝ) := t*(a t)^2 / H t
def C (t : ℝ) := t^2 / H t
def w (t : ℝ) := (1+3*t^2)*a t / H t

variable {x y t : ℝ}

lemma a_pos (ht : t ∈ openI) : 0 < a t := by
  unfold a
  nlinarith [ht.1,ht.2]

lemma H_pos (t : ℝ) : 0 < H t := by
  by_cases hn : t = 0
  · simp [H,a,hn]
  · exact add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero hn)

lemma smooth_A : ContDiff ℝ 1 A := by
  unfold A H a
  fun_prop (disch := exact fun x => (H_pos x).ne')
lemma smooth_B : ContDiff ℝ 1 B := by
  unfold B H a
  fun_prop (disch := exact fun x => (H_pos x).ne')
lemma smooth_C : ContDiff ℝ 1 C := by
  unfold C H a
  fun_prop (disch := exact fun x => (H_pos x).ne')
lemma smooth_w : ContDiff ℝ 1 w := by
  unfold w H a
  fun_prop (disch := exact fun x => (H_pos x).ne')
lemma smooth_X (ht : t ∈ openI) : ContDiffAt ℝ 1 X t := by
  have hp := a_pos ht
  unfold X a
  fun_prop (disch := exact pow_ne_zero 2 hp.ne')

lemma X_deriv (ht : t ∈ openI) : HasDerivAt X (X' t) t := by
  have hd := hasDerivAt_id' t
  have hp := a_pos ht
  apply (hd.div (((hd.pow 2).const_sub 1).pow 2) (pow_ne_zero 2 hp.ne')).congr_deriv
  simp only [Pi.pow_apply,X']
  unfold a at hp ⊢
  field_simp
  ring

lemma X'_pos (ht : t ∈ openI) : 0 < X' t := by
  have := a_pos ht
  unfold X'
  positivity

lemma X_mono : StrictMonoOn X openI := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun _ ht =>
    (X_deriv ht).continuousAt.continuousWithinAt)
  intro t ht
  have hu := interior_subset ht
  rw [(X_deriv hu).deriv]
  exact X'_pos hu

lemma X_surj (x : ℝ) : ∃ t ∈ openI, X t = x := by
  let f := fun t => t-x*(a t)^2
  have hc : Continuous f := by unfold f a; fun_prop
  have hl : f (-1) = -1 := by norm_num [f,a]
  have hr : f 1 = 1 := by norm_num [f,a]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) hc.continuousOn
    (show (0:ℝ) ∈ Icc (f (-1)) (f 1) by rw [hl,hr]; norm_num)
  have hm : t ∈ openI := by
    exact ⟨ht.1.lt_of_ne (by rintro rfl; linarith),ht.2.lt_of_ne (by rintro rfl; linarith)⟩
  refine ⟨t,hm,(div_eq_iff (pow_ne_zero 2 (a_pos hm).ne')).mpr (sub_eq_zero.mp he)⟩

def coord (x : ℝ) := (X_surj x).choose
lemma coord_mem (x : ℝ) : coord x ∈ openI := (X_surj x).choose_spec.1
@[simp] lemma X_coord (x : ℝ) : X (coord x) = x := (X_surj x).choose_spec.2
lemma coord_X (ht : t ∈ openI) : coord (X t) = t :=
  X_mono.injOn (coord_mem _) ht (X_coord _)
lemma coord_mono : StrictMono coord := by
  intro x y h
  apply (X_mono.lt_iff_lt (coord_mem x) (coord_mem y)).mp
  simpa

lemma coord_cont : Continuous coord := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt]
  refine tendsto_order.mpr ⟨fun y hy => ?_,fun y hy => ?_⟩
  · obtain ⟨t,ht,hu⟩ := exists_between (max_lt (coord_mem x).1 hy)
    have hm : t ∈ openI := ⟨(le_max_left _ _).trans_lt ht,hu.trans (coord_mem x).2⟩
    have hl := X_mono hm (coord_mem x) hu
    rw [X_coord] at hl
    filter_upwards [Ioi_mem_nhds hl] with v hv
    exact ((le_max_right _ _).trans_lt ht).trans (by simpa only [coord_X hm] using coord_mono (show X t < v from hv))
  · obtain ⟨t,ht,hu⟩ := exists_between (lt_min (coord_mem x).2 hy)
    have hm : t ∈ openI := ⟨(coord_mem x).1.trans ht,hu.trans_le (min_le_left _ _)⟩
    have hl := X_mono (coord_mem x) hm ht
    rw [X_coord] at hl
    filter_upwards [Iio_mem_nhds hl] with v hv
    exact lt_trans (by simpa only [coord_X hm] using coord_mono (show v < X t from hv)) (hu.trans_le (min_le_right _ _))

lemma coord_top : Tendsto coord atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun y hy => ?_,fun y hy =>
    Eventually.of_forall fun x => (coord_mem x).2.trans hy⟩
  obtain ⟨t,ht,hu⟩ := exists_between (max_lt (by norm_num : (-1:ℝ) < 1) hy)
  have hm : t ∈ openI := ⟨(le_max_left _ _).trans_lt ht,hu⟩
  filter_upwards [eventually_ge_atTop (X t)] with x hx
  exact ((le_max_right _ _).trans_lt ht).trans_le
    (by simpa only [coord_X hm] using coord_mono.monotone hx)

lemma coord_bot : Tendsto coord atBot (𝓝 (-1)) := by
  refine tendsto_order.mpr ⟨fun y hy => Eventually.of_forall fun x => hy.trans (coord_mem x).1,
    fun y hy => ?_⟩
  obtain ⟨t,ht,hu⟩ := exists_between (lt_min (by norm_num : (-1:ℝ) < 1) hy)
  have hm : t ∈ openI := ⟨ht,hu.trans_le (min_le_left _ _)⟩
  filter_upwards [eventually_le_atBot (X t)] with x hx
  exact lt_of_le_of_lt (by simpa only [coord_X hm] using coord_mono.monotone hx)
    (hu.trans_le (min_le_right _ _))

lemma X_top : Tendsto X (𝓝[<] 1) atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [Ioo_mem_nhdsLT (coord_mem b).2] with t ht
  have hm : t ∈ openI := ⟨(coord_mem b).1.trans ht.1,ht.2⟩
  simpa using (X_mono (coord_mem b) hm ht.1).le

lemma X_bot : Tendsto X (𝓝[>] (-1)) atBot := by
  apply tendsto_atBot.mpr
  intro b
  filter_upwards [Ioo_mem_nhdsGT (coord_mem b).1] with t ht
  have hm : t ∈ openI := ⟨ht.1,ht.2.trans (coord_mem b).2⟩
  simpa using (X_mono hm (coord_mem b) ht.2).le

lemma A_eq (ht : t ∈ openI) : A t = 1/(1+(X t)^2) := by
  have hp := a_pos ht
  have hh := H_pos t
  unfold A X
  field_simp
  unfold H
  ring

lemma B_eq (ht : t ∈ openI) : B t = X t * A t := by
  have hp := a_pos ht
  unfold B X A
  field_simp

lemma C_eq (ht : t ∈ openI) : C t = (X t)^2 * A t := by
  have hp := a_pos ht
  unfold C X A
  field_simp

lemma w_eq (ht : t ∈ openI) : w t = X' t * A t := by
  have hp := a_pos ht
  unfold w X' A
  field_simp

lemma A_pos (ht : t ∈ openI) : 0 < A t := by rw [A_eq ht]; positivity
lemma w_pos (ht : t ∈ openI) : 0 < w t := by rw [w_eq ht]; exact mul_pos (X'_pos ht) (A_pos ht)

lemma edge {t : ℝ} (ht : t = -1 ∨ t = 1) : A t = 0 ∧ B t = 0 ∧ C t = 1 ∧ w t = 0 := by
  rcases ht with rfl|rfl <;> norm_num [A,B,C,w,a,H]

end I41.Lower.Line
