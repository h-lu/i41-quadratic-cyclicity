module

public import I41.Finite.Arcs

@[expose] public section

/-! The two regular maps have nonzero derivatives at the center.
We compare the displacement from the invariant parabola with an
exponential lower bound on a whole regular arc. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41.Finite
open Circuit Lower I41.Count

namespace Side
variable {s : Side} {b : Block} {C z t : ℝ} {k : Param} {y : ℝ → ℝ}

lemma Run.good (p : s.Run b C k y) (ht : t ∈ T) : s.accepts b C (k,t,y t) :=
  interior_subset (p.mem _ ht)

lemma Run.pos (p : s.Run b C k y) (ht : t ∈ T) : 0 < s.P b k t (y t) := (p.good ht).2.1

lemma lift_cd (b : Block) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun k : Param => (k,vertical k.2)) (mid b) := by
  have hz : (mid b).2 ≠ 0 := (zΓ_pos b.δpos.ne').ne'
  unfold vertical
  fun_prop (disch := exact hz)

lemma regular_near (s : Side) (b : Block) :
    ∃ C, ∀ᶠ k in 𝓝 (mid b), s.Run b C k (s.path b k) := by
  obtain ⟨C,p⟩ := s.base_run b
  exact ⟨C,(lift_cd b).continuousAt.tendsto.eventually p.persistence.1⟩

lemma output_cd (s : Side) (b : Block) :
    ContDiffAt ℝ (⊤ : ℕ∞) (uncurry (s.output b)) (mid b) := by
  obtain ⟨C,p⟩ := s.base_run b
  have hy := (p.persistence.2 1 one_T).comp (mid b)
    (f:=fun k : Param => (k,vertical k.2)) (lift_cd b)
  have hn := (safe_center s.face 0).n_cd.comp (mid b)
    (f:=fun k : Param => (k.1,s.face))
    (show ContDiffAt ℝ (⊤ : ℕ∞) (fun k : Param => (k.1,s.face)) (mid b) by fun_prop)
  exact hn.sub hy

lemma output_val (s : Side) (b : Block) : s.output b center (zΓ b.δ) = target := by
  obtain ⟨C,p⟩ := s.base_run b
  have he : s.path b (mid b) 1 = s.basePath b 1 := p.regular.solve_eq one_T
  change n center s.face-s.path b (mid b) 1 = _
  rw [he,basePath,loc_one,n_center,target,← s.face_sq]
  unfold X Y
  ring

def gap (s : Side) (b : Block) (z : ℝ) := vertical z-Y (s.v b/z)
def deviation (s : Side) (b : Block) (z : ℝ) (y : ℝ → ℝ) (t : ℝ) :=
  y t-Y (s.loc b z t)

lemma gap_zero (s : Side) (b : Block) : s.gap b (zΓ b.δ) = 0 := by
  have h := s.base_vertical b
  rw [basePath,loc_zero] at h
  exact sub_eq_zero.mpr h.symm

lemma gap_d (s : Side) (b : Block) :
    HasDerivAt (s.gap b) ((b.δ^2-zΓ b.δ)/zΓ b.δ^3) (zΓ b.δ) := by
  have hp := zΓ_pos b.δpos.ne'
  have hd := (hasDerivAt_id' (zΓ b.δ))
  have hf := (hasDerivAt_const (zΓ b.δ) (1:ℝ)).div hd hp.ne'
  have hx := (hasDerivAt_const (zΓ b.δ) (s.v b)).div hd hp.ne'
  apply (hf.sub ((Y_d _).comp _ hx)).congr_deriv
  rw [← s.v_sq b]
  simp only [Pi.div_apply]
  field_simp;ring

lemma gap_positive (b : Block) : 0 < (b.δ^2-zΓ b.δ)/zΓ b.δ^3 := by
  have hz := zΓ_pos b.δpos.ne'
  exact div_pos (by nlinarith only [zΓ_eq b.δ,hz,sq_nonneg (zΓ b.δ)]) (pow_pos hz _)

lemma dev_init (p : s.Run b C (center,z) y) :
    s.deviation b z y 0 = s.gap b z := by rw [deviation,loc_zero,p.init];rfl

lemma dev_end (s : Side) (b : Block) (z : ℝ) :
    s.deviation b z (s.path b (center,z)) 1 = target-s.output b center z := by
  rw [deviation,loc_one,output,n_center,target,← s.face_sq]
  unfold X Y
  ring

lemma dev_cont (p : s.Run b C (center,z) y) : ContinuousOn (s.deviation b z y) T :=
  p.cont.sub ((continuous_iff_continuousAt.mpr (fun x => (Y_d x).continuousAt)).comp
    (s.loc_cont b z)).continuousOn

lemma dev_d (p : s.Run b C (center,z) y) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (s.deviation b z y)
      (s.coeff b (center,z) t (y t)*s.deviation b z y t) t := by
  have hp := p.pos (Ioo_subset_Icc_self ht)
  have hd := (p.ode t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have he : s.Q b (center,z) t (y t)-s.loc b z t*s.P b (center,z) t (y t) =
      2*s.loc b z t*s.deviation b z y t := by
    simp only [P,Q,field_center,canonical_eval,deviation,Y]
    ring
  refine (hd.sub ((Y_d _).comp t (s.loc_d b z t))).congr_deriv ?_
  rw [rhs,coeff]
  dsimp only
  field_simp
  linear_combination s.len b z*he

lemma dev_bound (p : s.Run b C (center,z) y) (hz : 0 ≤ s.gap b z) :
    exp (-C)*s.gap b z ≤ s.deviation b z y 1 := by
  let w := fun u : ℝ => exp (-C*u)*s.gap b z
  have hd (t) : HasDerivAt w (-C*w t) t :=
    ((((hasDerivAt_id' t).const_mul (-C)).exp).mul_const _).congr_deriv (by unfold w;ring)
  have hw : w 1 ≤ s.deviation b z y 1 := by
    refine linear_barrier (k:=C) zero_le_one
      (fun _ _ => (hd _).continuousAt.continuousWithinAt) (dev_cont p) ?_ ?_
    · rw [dev_init p];simp [w]
    intro t ht hh
    refine ⟨_,_,hd _,dev_d p ht,?_⟩
    have hb : |s.coeff b (center,z) t (y t)| < C :=
      (p.good (Ioo_subset_Icc_self ht)).2.2.2
    have h₁ := mul_le_mul_of_nonneg_right (abs_lt.mp hb).1.le
      (show 0 ≤ w t by unfold w;positivity)
    have h₂ := mul_le_mul_of_nonneg_right (abs_lt.mp hb).2.le (sub_nonneg.mpr hh.le)
    linarith only [h₁,h₂]
  simpa only [w,mul_one] using hw

end Side

lemma slope_order {f g : ℝ → ℝ} {a u v : ℝ} (hf : HasDerivAt f u a) (hg : HasDerivAt g v a)
    (h₀ : f a = g a) (h : ∀ᶠ x in 𝓝[>] a, f x ≤ g x) : u ≤ v := by
  have hq : 𝓝[>] a ≤ 𝓝[≠] a := nhdsWithin_mono _ (fun _ ha => (show a < _ from ha).ne')
  refine le_of_tendsto_of_tendsto (hf.tendsto_slope.mono_left hq)
    (hg.tendsto_slope.mono_left hq) ?_
  filter_upwards [h,self_mem_nhdsWithin] with x hx hx'
  rw [slope_def_field,slope_def_field,h₀]
  exact div_le_div_of_nonneg_right (sub_le_sub hx le_rfl) (sub_nonneg.mpr (show a < x from hx').le)

namespace Side

lemma gap_nonneg (s : Side) (b : Block) {z : ℝ} (hz : zΓ b.δ ≤ z) : 0 ≤ s.gap b z := by
  have hp := zΓ_pos b.δpos.ne'
  have hz' := hp.trans_le hz
  have he : s.gap b z = (z-zΓ b.δ)*(z+zΓ b.δ+2)/(2*z^2) := by
    rw [gap,Y,vertical]
    field_simp
    linear_combination (zΓ_eq b.δ) - (s.v_sq b)
  rw [he]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hz) (by positivity)) (by positivity)

theorem output_neg (s : Side) (b : Block) :
    deriv (s.output b center) (zΓ b.δ) < 0 := by
  obtain ⟨C,p⟩ := s.regular_near b
  have hi : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (center,z)) (zΓ b.δ) := by fun_prop
  have hd : DifferentiableAt ℝ (s.output b center) (zΓ b.δ) :=
    ((s.output_cd b).comp (zΓ b.δ) (f:=fun z => (center,z)) hi).differentiableAt (by simp)
  have he : exp (-C)*s.gap b (zΓ b.δ) = target-s.output b center (zΓ b.δ) := by
    rw [s.gap_zero b,s.output_val b,mul_zero,sub_self]
  have h : ∀ᶠ z in 𝓝[>] (zΓ b.δ), exp (-C)*s.gap b z ≤ target-s.output b center z := by
    filter_upwards [(hi.continuousAt.tendsto.eventually p).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z h₁ hz
    rw [← dev_end]
    exact dev_bound h₁ (s.gap_nonneg b (show zΓ b.δ < z from hz).le)
  have hu := slope_order ((s.gap_d b).const_mul (exp (-C)))
    (hd.hasDerivAt.const_sub target) he h
  exact neg_pos.mp ((mul_pos (exp_pos _) (gap_positive b)).trans_le hu)

end Side

end I41.Finite
