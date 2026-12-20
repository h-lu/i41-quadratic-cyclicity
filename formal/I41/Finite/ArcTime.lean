module

public import I41.Finite.Regular

@[expose] public section

/-! Restore physical time on both regular arcs. On the right arc the
angle with the high ray controls all possible intermediate hits. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41.Finite
open Circuit Lower
namespace Side

def track (s : Side) (b : Block) (k : Param) (y : ℝ → ℝ) (t : ℝ) : Plane :=
  (s.loc b k.2 t,y t)
def time (s : Side) (b : Block) (k : Param) (y : ℝ → ℝ) (t : ℝ) :=
  s.len b k.2/s.P b k t (y t)

variable {s : Side} {b : Block} {C t : ℝ} {k : Param} {y : ℝ → ℝ}

lemma Run.time_cont (p : s.Run b C k y) : ContinuousOn (s.time b k y) T := by
  have h : ContinuousOn (fun u => s.P b k u (y u)) T := by
    intro t ht
    have hq : ContinuousWithinAt (fun u => (k,u,y u)) T t :=
      continuousWithinAt_const.prodMk (continuousWithinAt_id.prodMk (p.cont t ht))
    exact (smooth_P (s:=s) (b:=b) (q:=(k,t,y t)) (p.good ht).1).continuousAt.comp_continuousWithinAt
      (f:=fun u => (k,u,y u)) hq
  exact continuousOn_const.div h fun _ ht => (p.pos ht).ne'

lemma Run.ode_time (p : s.Run b C k y) (ht : t ∈ T) :
    HasDerivWithinAt (s.track b k y)
      (s.time b k y t • (field k.1).eval (s.track b k y t)) T t := by
  have hp := p.pos ht
  refine ((s.loc_d b k.2 t).hasDerivWithinAt.prodMk (p.ode t ht)).congr_deriv ?_
  apply Prod.ext
  · change s.len b k.2 = s.time b k y t*s.P b k t (y t)
    rw [time,div_mul_cancel₀ _ hp.ne']
  · change s.rhs b k t (y t) = s.time b k y t*s.Q b k t (y t)
    rw [time,rhs]
    ring

lemma Run.start (p : s.Run b C k y) : s.track b k y 0 = affine (s.v b) k.2 := by
  rw [track,p.init,loc_zero];rfl

lemma finish (s : Side) (b : Block) (k : Param) :
    s.track b k (s.path b k) 1 = point k.1 s.face (s.output b k.1 k.2) := by
  rw [track,loc_one,output,point,sub_sub_cancel]

lemma left_away (h : 0 < left.len b k.2) (ht : t ∈ T) :
    left.track b k y t ∉ ray b := by
  have hl : left.loc b k.2 t ≤ left.loc b k.2 1 := by
    simp only [loc]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ht.2 h.le)
  rw [loc_one] at hl
  apply away
  change left.loc b k.2 t ≤ 0
  apply hl.trans
  norm_num [X,face,rad]

lemma Run.right_away (p : right.Run b C k y) (h : right.len b k.2 < 0) (ht : t ∈ Ioo (0:ℝ) 1) :
    right.track b k y t ∉ ray b := by
  intro hm
  let d (u : ℝ) := right.loc b k.2 u-b.δ*y u
  have h₀ : d 0 = 0 := by
    simp only [d,p.init,loc_zero,v,vertical];ring
  have ht₀ : d t = 0 := sub_eq_zero.mpr hm.2
  have hsub : Icc 0 t ⊆ T := Icc_subset_Icc le_rfl ht.2.le
  have hc : ContinuousOn d (Icc 0 t) :=
    (right.loc_cont b k.2).continuousOn.sub (continuousOn_const.mul (p.cont.mono hsub))
  have hs : StrictMonoOn d (Icc 0 t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc ?_
    rw [interior_Icc]
    intro u hu
    have hi := hsub (Ioo_subset_Icc_self hu)
    have hd := (p.ode u hi).hasDerivAt (Icc_mem_nhds hu.1 (hu.2.trans ht.2))
    have hD : HasDerivAt d (right.len b k.2-b.δ*right.rhs b k u (y u)) u :=
      (right.loc_d b _ _).sub (hd.const_mul _)
    rw [hD.deriv]
    have hl : right.loc b k.2 t ≤ right.loc b k.2 u := by
      simp only [loc]; exact add_le_add le_rfl (mul_le_mul_of_nonpos_left hu.2.le h.le)
    have hp := p.pos hi
    have hm' : 3/2 < b.δ*right.loc b k.2 u := lt_of_lt_of_le hm.1
      (mul_le_mul_of_nonneg_left hl b.δpos.le)
    have hq := (p.good hi).2.2.1.resolve_left (not_lt.mpr hm'.le)
    change right.P b k u (y u)-b.δ*right.Q b k u (y u) < 0 at hq
    rw [rhs,← mul_div_assoc,sub_pos,div_lt_iff₀ hp]
    linarith only [mul_pos_of_neg_of_neg h hq]
  have hh := hs (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le) ht.1
  exact hh.ne (h₀.trans ht₀.symm)

lemma arrive (b : Block) : ∀ᶠ k in 𝓝 (mid b),
    Traverse (field k.1) (ray b) (affine (-b.δ) k.2)
      (point k.1 (-rad) (left.output b k.1 k.2)) := by
  obtain ⟨_,h⟩ := left.regular_near b
  have hc : ContinuousAt (fun k : Param => left.len b k.2) (mid b) := by
    unfold len
    fun_prop (disch := exact (zΓ_pos b.δpos.ne').ne')
  filter_upwards [h,hc.tendsto.eventually_const_lt (left_len b)] with k p hp
  have H := Traverse.positive (F:=field k.1) p.time_cont
    (fun _ ht => div_pos hp (p.pos ht)) (fun _ ht => p.ode_time ht)
    (fun _ ht => left_away hp (Ioo_subset_Icc_self ht))
  rw [p.start,finish] at H
  exact H

lemma depart (b : Block) : ∀ᶠ k in 𝓝 (mid b),
    Traverse (field k.1) (ray b) (point k.1 rad (right.output b k.1 k.2))
      (affine b.δ k.2) := by
  obtain ⟨_,h⟩ := right.regular_near b
  have hc : ContinuousAt (fun k : Param => right.len b k.2) (mid b) := by
    unfold len
    fun_prop (disch := exact (zΓ_pos b.δpos.ne').ne')
  filter_upwards [h,hc.tendsto.eventually_lt_const (right_len b)] with k p hp
  have H := Traverse.negative (F:=field k.1) p.time_cont
    (fun _ ht => div_neg_of_neg_of_pos hp (p.pos ht)) (fun _ ht => p.ode_time ht)
    (fun _ ht => p.right_away hp ht)
  rw [p.start,finish] at H
  exact H

end Side

end I41.Finite
