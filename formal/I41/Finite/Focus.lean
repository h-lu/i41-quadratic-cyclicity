module

public import I41.Finite.Box

@[expose] public section

/-! Uniform focusing at the right face. The attracting strip has width
tending to zero at the middle. On its right half, comparison with the
unperturbed graph controls the exit for every input in the strip. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41.Finite
open Circuit I41.Count Lower

def target : ℝ := rad^2/2
def reference (t : ℝ) := (axis t)^2/2

lemma target_pos : 0 < target := by norm_num [target,rad]
lemma reference_half : reference (1/2) = 0 := by rw [reference,axis_half];norm_num
lemma reference_end : reference 1 = target := by rw [reference,axis_one,target]
lemma reference_d (t : ℝ) : HasDerivAt reference (2*rad*axis t) t :=
  (((axis_deriv t).pow 2).div_const 2).congr_deriv (by norm_num;ring)

def flatten (f : (Params × ℝ) → ℝ → ℝ) (θ : Params) (q : Plane) := f (θ,q.1) q.2

lemma flatten_cont {f : (Params × ℝ) → ℝ → ℝ} {θ : Params} {p : Plane}
    (h : ContinuousAt (uncurry f) ((θ,p.1),p.2)) :
    ContinuousAt (uncurry (flatten f)) (θ,p) := by
  have hi : ContinuousAt (fun q : Params × Plane => ((q.1,q.2.1),q.2.2)) (θ,p) := by fun_prop
  exact h.comp (f:=fun q : Params × Plane => ((q.1,q.2.1),q.2.2)) hi

def flatB := flatten B

lemma flatB_cd (p : Plane) : ContinuousAt (uncurry flatB) (center,p) :=
  flatten_cont (f:=B) (θ:=center) (p:=p) (safe_center p.1 p.2).B_cd.continuousAt

lemma drift_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ θ in 𝓝 center, ∀ p ∈ square, |flatB θ p-flatB center p| < ε := by
  exact uniform_diff (f:=flatB) (isCompact_Icc.prod isCompact_Icc) hε (fun p _ => flatB_cd p)

structure Close (θ : Params) (ε : ℝ) : Prop where
  pos : 0 < ε
  a : ∀ x ∈ inner, |force θ x-force center x| < ε/4
  b : ∀ x ∈ inner, ∀ z ∈ inner, |drift θ x z-drift center x z| < ε/4

lemma close_near {ε : ℝ} (hε : 0 < ε) : ∀ᶠ θ in 𝓝 center, Close θ ε := by
  have h : 0 < ε/4 := by positivity
  filter_upwards [force_uniform h,drift_uniform h] with θ h₁ h₂
  exact ⟨hε,h₁,fun x hx z hz => h₂ (x,z) ⟨hx,hz⟩⟩

variable {θ : Params} {x z t ε h : ℝ}

lemma Close.error (p : Close θ ε) (hx : x ∈ inner) (hz : z ∈ Ioc 0 rad) :
    |(force θ x+drift θ x z*z-x*z)-((-2+2*x)*(z-x^2/2))| < ε/2 := by
  have he : (force θ x+drift θ x z*z-x*z)-((-2+2*x)*(z-x^2/2)) =
      force θ x-force center x+(drift θ x z-drift center x z)*z := by
    rw [force_center,drift_center];ring
  rw [he]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul,abs_of_pos hz.1]
  have hl := mul_le_mul (p.b _ hx _ (small_inner hz)).le (hz.2.trans
    (by norm_num [rad] : rad ≤ 1)) hz.1.le (by linarith [p.pos])
  linarith only [p.a _ hx,hl]

lemma Close.compare (p : Close θ ε) (ht : t ∈ T) (hz : z ∈ Ioc 0 rad) :
    (z ≤ reference t-ε → 2*rad*axis t < (neck θ).rhs t z) ∧
    (reference t+ε ≤ z → (neck θ).rhs t z < 2*rad*axis t) := by
  have hx := axis_mem ht
  have hs : -2+2*axis t ≤ -1 := by linarith [hx.2,show rad = 1/100 by rfl]
  have he := abs_lt.mp (p.error hx hz)
  change (z ≤ axis t^2/2-ε → 2*rad*axis t < 2*rad*(force θ (axis t)/z+drift θ (axis t) z)) ∧
    (axis t^2/2+ε ≤ z → 2*rad*(force θ (axis t)/z+drift θ (axis t) z) < 2*rad*axis t)
  have hr := mul_pos two_pos rad_pos
  constructor
  · intro hu
    have hl := mul_le_mul_of_nonpos_right hs
      (show z-axis t^2/2 ≤ 0 by linarith [p.pos])
    apply mul_lt_mul_of_pos_left _ hr
    rw [← sub_lt_iff_lt_add,lt_div_iff₀ hz.1]
    linarith only [hl,hu,he.1,p.pos]
  · intro hu
    have hl := mul_le_mul_of_nonneg_right hs
      (show 0 ≤ z-axis t^2/2 by linarith [p.pos])
    apply mul_lt_mul_of_pos_left _ hr
    rw [← lt_sub_iff_add_lt,div_lt_iff₀ hz.1]
    linarith only [hl,hu,he.2,p.pos]

lemma Close.middle (p : Close θ ε) (P : (neck θ).Passage h) :
    (neck θ).path (1/2) h < ε := by
  have ha := (P.bounds (1/2) (by norm_num [T])).2
  change _ ≤ force θ (axis (1/2)) at ha
  rw [axis_half] at ha
  have h₀ := (abs_lt.mp (p.a 0 zero_inner)).2
  rw [force_center] at h₀
  linarith only [ha,h₀,p.pos]

lemma Close.focusing (p : Close θ ε) (P : (neck θ).Passage h) :
    |(neck θ).exit h-target| ≤ ε := by
  let y := fun t => (neck θ).path t h
  have hab : (1:ℝ)/2 ≤ 1 := by norm_num
  have hsub : Icc (1/2:ℝ) 1 ⊆ T := Icc_subset_Icc (by norm_num) le_rfl
  have hc : ContinuousOn reference (Icc (1/2:ℝ) 1) :=
    fun _ _ => (reference_d _).continuousAt.continuousWithinAt
  have hy : ContinuousOn y (Icc (1/2:ℝ) 1) := P.path_cont.mono hsub
  have hi (t : ℝ) (ht : t ∈ Ioo (1/2:ℝ) 1) : t ∈ interior T := by
    rw [T,interior_Icc]; exact ⟨lt_trans (by norm_num) ht.1,ht.2⟩
  have h₁ : (fun t => reference t-ε) 1 ≤ y 1 := by
    refine barrier hab (hc.sub continuousOn_const) hy ?_ ?_
    · rw [Pi.sub_apply,reference_half]
      linarith only [show 0 < y (1/2) from (P.value (by norm_num [T])).1,p.pos]
    · intro t ht he
      have hm := interior_subset (hi t ht)
      exact ⟨_,_,(reference_d _).sub_const ε,P.ode (hi _ ht),
        ((p.compare hm (P.value hm)).1 he.le).le⟩
  have h₂ : y 1 ≤ (fun t => reference t+ε) 1 := by
    refine barrier hab hy (hc.add continuousOn_const) ?_ ?_
    · rw [Pi.add_apply,reference_half,zero_add]; exact (p.middle P).le
    · intro t ht he
      have hm := interior_subset (hi t ht)
      exact ⟨_,_,P.ode (hi _ ht),(reference_d _).add_const ε,
        ((p.compare hm (P.value hm)).2 he.le).le⟩
  simp only [reference_end] at h₁ h₂
  change |y 1-target| ≤ ε
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

lemma exit_near {P : Params → ℝ → Prop}
    (H : ∀ᶠ p : Params × ℝ in 𝓝 (center,target), P p.1 p.2) :
    ∀ᶠ θ in 𝓝 center, ∀ h, (neck θ).Passage h → P θ ((neck θ).exit h) := by
  rw [nhds_prod_eq] at H
  obtain ⟨a,ha,b,hb,hab⟩ := eventually_prod_iff.mp H
  obtain ⟨ε,hε,hε'⟩ := Metric.eventually_nhds_iff.mp hb
  filter_upwards [ha,close_near (half_pos hε)] with θ hθ hc h hP
  apply hab hθ
  apply hε'
  rw [Real.dist_eq]
  exact (hc.focusing hP).trans_lt (half_lt_self hε)

lemma slope_near {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ θ in 𝓝 center, ∀ h, (neck θ).Passage h → deriv (neck θ).exit h < δ := by
  filter_upwards [stable_near,force_uniform (mul_pos hδ target_pos)] with θ hs hf h P
  refine (P.slope (show (1/2:ℝ) ∈ T by norm_num [T])).trans_lt ?_
  rw [div_lt_iff₀ (P.passing 0 zero_T)]
  have H : target < (neck θ).a 0 := hs.entrance
  apply lt_trans _ (mul_lt_mul_of_pos_left H hδ)
  change force θ (axis (1/2)) < _
  rw [axis_half]
  have ha := (abs_lt.mp (hf _ zero_inner)).2
  rw [force_center] at ha
  linarith only [ha]

end I41.Finite
