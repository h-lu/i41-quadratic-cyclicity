module

public import I41.Count.Arm

@[expose] public section

/-! Differential inequalities on a closed subinterval. Both comparison
lemmas only require derivatives in its interior. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count

variable {s : Arm} {a b x : ℝ} {f g : ℝ → ℝ}

lemma subspan (ha : a ∈ s.I) (hb : b ∈ s.I) : Icc a b ⊆ s.I :=
  Icc_subset_Icc ha.1 hb.2

lemma inside (ha : a ∈ s.I) (hb : b ∈ s.I) (hx : x ∈ Ioo a b) : x ∈ interior s.I := by
  rw [Arm.I,interior_Icc]
  exact Ioo_subset_Ioo ha.1 hb.2 hx

lemma growth (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, ∃ d, HasDerivAt f d x ∧ 0 ≤ d) : f a ≤ f b := by
  have h : MonotoneOn f (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc ?_ ?_ <;> rw [interior_Icc]
    · intro x hx
      obtain ⟨_,h₁,_⟩ := hd _ hx
      exact h₁.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨_,h₁,h₂⟩ := hd _ hx
      rw [h₁.deriv]; exact h₂
  exact h (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

lemma compare_change (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ioo a b, ∃ u v, HasDerivAt f u x ∧ HasDerivAt g v x ∧ u ≤ v) :
    f b-f a ≤ g b-g a := by
  have h : (g-f) a ≤ (g-f) b := by
    apply growth hab (hg.sub hf)
    intro x hx
    obtain ⟨u,v,h₁,h₂,h₃⟩ := hd _ hx
    exact ⟨_,h₂.sub h₁,sub_nonneg.mpr h₃⟩
  simp only [Pi.sub_apply] at h
  linarith

lemma barrier (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (ha : f a ≤ g a)
    (hd : ∀ x ∈ Ioo a b, g x < f x →
      ∃ u v, HasDerivAt f u x ∧ HasDerivAt g v x ∧ u ≤ v) : f b ≤ g b := by
  by_contra! h
  have hs := isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le hf hg)
    (fun _ hx => hx.1)
  obtain ⟨c,⟨hc,hc'⟩,hmax⟩ := hs.exists_isGreatest ⟨a,left_mem_Icc.mpr hab,ha⟩
  have sub := Icc_subset_Icc hc.1 (le_refl b)
  have H : f b-f c ≤ g b-g c := by
    apply compare_change hc.2 (hf.mono sub) (hg.mono sub)
    intro x hx
    apply hd x (Ioo_subset_Ioo hc.1 le_rfl hx)
    exact lt_of_not_ge (fun hn => hx.1.not_ge (hmax ⟨sub (Ioo_subset_Icc_self hx), hn⟩))
  linarith

lemma contact (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (ha : f a < g a)
    (hd : ∀ x ∈ Ioo a b, f x = g x →
      ∃ u v, HasDerivAt f u x ∧ HasDerivAt g v x ∧ u < v) : f b ≤ g b := by
  by_contra! h
  have C := hf.sub hg
  have h₀ : 0 ∈ Icc ((f-g) a) ((f-g) b) := ⟨sub_nonpos.mpr ha.le,sub_nonneg.mpr h.le⟩
  have hs := isCompact_Icc.of_isClosed_subset
    ((isClosed_Icc.isClosed_le hf hg).inter (isClosed_Icc.isClosed_le hg hf))
    (fun _ hx => hx.1.1)
  obtain ⟨d,hda,hd0⟩ := intermediate_value_Icc hab C h₀
  have he := sub_eq_zero.mp (show f d-g d = 0 from hd0)
  obtain ⟨c,⟨⟨hc,hc'⟩,⟨_,hc''⟩⟩,hmax⟩ :=
    hs.exists_isGreatest ⟨d,⟨hda,he.le⟩,hda,he.ge⟩
  have hca : a < c := hc.1.lt_of_ne (by rintro rfl; exact ha.not_ge hc'')
  have hcb : c < b := hc.2.lt_of_ne (by rintro rfl; exact h.not_ge hc')
  obtain ⟨u,v,h₁,h₂,h₃⟩ := hd c ⟨hca,hcb⟩ (le_antisymm hc' hc'')
  have ht : Tendsto (slope (f-g) c) (𝓝[>] c) (𝓝 (u-v)) :=
    (h₁.sub h₂).tendsto_slope.mono_left (nhdsWithin_mono _ (fun _ hx => (show c < _ from hx).ne'))
  obtain ⟨x,hx,hx'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hcb)).and
    (ht.eventually (gt_mem_nhds (sub_neg.mpr h₃)))).exists
  rw [slope_def_field, Pi.sub_apply,Pi.sub_apply,sub_eq_zero.mpr (le_antisymm hc' hc''),
      sub_zero,div_lt_iff₀ (sub_pos.mpr hx.1),zero_mul] at hx'
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc hx.2.le
    (C.mono (Icc_subset_Icc (hca.trans hx.1).le le_rfl)) (show 0 ∈ Icc ((f-g) x) ((f-g) b)
      from ⟨hx'.le,h₀.2⟩)
  have hey := sub_eq_zero.mp (show f y-g y = 0 from hy')
  have hya : y ∈ Icc a b := ⟨(hca.trans hx.1).le.trans hy.1,hy.2⟩
  exact (lt_of_lt_of_le hx.1 hy.1).not_ge (hmax ⟨⟨hya,hey.le⟩,hya,hey.ge⟩)

lemma linear_barrier {k : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (ha : f a ≤ g a)
    (hd : ∀ x ∈ Ioo a b, g x < f x →
      ∃ u v, HasDerivAt f u x ∧ HasDerivAt g v x ∧ u-v ≤ k*(f x-g x)) : f b ≤ g b := by
  let F (t : ℝ) := (f t-g t)*exp (-k*t)
  have hc : ContinuousOn F (Icc a b) :=
    (hf.sub hg).mul ((continuous_const.mul continuous_id).rexp.continuousOn)
  have h : F b ≤ (fun _ : ℝ => (0 : ℝ)) b := by
    apply barrier hab hc continuousOn_const (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ha) (exp_pos _).le)
    intro t ht hp
    have hpos : g t < f t := sub_pos.mp
      (pos_of_mul_pos_left hp (exp_pos _).le)
    obtain ⟨u,v,h₁,h₂,h₃⟩ := hd t ht hpos
    refine ⟨_,_,(h₁.sub h₂).mul (((hasDerivAt_id' t).const_mul (-k)).exp),
      hasDerivAt_const _ _,?_⟩
    simp only [Pi.sub_apply]
    linarith only [mul_le_mul_of_nonneg_right h₃ (exp_pos (-k*t)).le]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left h (exp_pos _))

lemma compare_abs (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ioo a b, ∃ u v, HasDerivAt f u x ∧ HasDerivAt g v x ∧ |u| ≤ v) :
    |f b-f a| ≤ g b-g a := by
  apply abs_le.mpr
  constructor
  · have H : (-f) b-(-f) a ≤ g b-g a := by
      apply compare_change hab hf.neg hg
      intro t ht
      obtain ⟨u,v,h₁,h₂,h₃⟩ := hd t ht
      exact ⟨_,_,h₁.neg,h₂,(neg_le_abs _).trans h₃⟩
    simp only [Pi.neg_apply] at H
    linarith
  · apply compare_change hab hf hg
    intro t ht
    obtain ⟨u,v,h₁,h₂,h₃⟩ := hd t ht
    exact ⟨_,_,h₁,h₂,(le_abs_self _).trans h₃⟩

end I41.Count
