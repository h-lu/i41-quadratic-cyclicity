module

public import I41.Finite.Nullcline

@[expose] public section

/-! A fixed box for the physical five-parameter system. All regularity
bounds are uniform in the parameters, including both sides of the
saddle-node bifurcation. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41.Finite
open Circuit I41.Count Lower

def rad : ℝ := 1/100
lemma rad_pos : 0 < rad := by norm_num [rad]
def inner := Icc (-rad) rad
def square := inner ×ˢ inner
def axis (t : ℝ) := -rad+2*rad*t
def neck (θ : Params) : Neck :=
  ⟨2*rad,rad,fun t => force θ (axis t),fun t => drift θ (axis t)⟩

lemma axis_zero : axis 0 = -rad := by simp [axis]
lemma axis_half : axis (1/2) = 0 := by unfold axis;ring
lemma axis_one : axis 1 = rad := by unfold axis;ring
lemma axis_mem {t : ℝ} (ht : t ∈ T) : axis t ∈ inner := by
  unfold axis inner rad
  constructor <;> linarith [ht.1,ht.2]

lemma axis_deriv (t : ℝ) : HasDerivAt axis (2*rad) t :=
  (((hasDerivAt_id' t).const_mul (2*rad)).const_add (-rad)).congr_deriv (by ring)

lemma zero_inner : 0 ∈ inner := ⟨neg_nonpos.mpr rad_pos.le,rad_pos.le⟩
lemma left_inner : -rad ∈ inner := left_mem_Icc.mpr (neg_le_self rad_pos.le)
lemma right_inner : rad ∈ inner := right_mem_Icc.mpr (neg_le_self rad_pos.le)
lemma small_inner {z : ℝ} (hz : z ∈ Ioc 0 rad) : z ∈ inner := ⟨zero_inner.1.trans hz.1.le,hz.2⟩

structure Bounds (θ : Params) (x z : ℝ) : Prop extends Safe θ x z where
  vary : |deriv (force θ) x| ≤ 1/10
  range : drift θ x z ∈ Icc (-9/4) (-7/4)
  low : |pd B (θ,x) z| ≤ 1
  mid : |pd (pd B) (θ,x) z| ≤ 1
  high : |pd (pd (pd B)) (θ,x) z| ≤ 1

def Stable (θ : Params) :=
  (∀ x ∈ inner, ∀ z ∈ inner, Bounds θ x z) ∧
  (∀ x ∈ inner, |force θ x-force center x| < rad^2/10)

lemma uniform_near {Λ Ω : Type*} [TopologicalSpace Λ] [TopologicalSpace Ω]
    {k : Λ} {K : Set Ω} (hK : IsCompact K) {P : Λ → Ω → Prop}
    (h : ∀ x ∈ K, ∀ᶠ p : Λ × Ω in 𝓝 (k,x), P p.1 p.2) :
    ∀ᶠ k' in 𝓝 k, ∀ x ∈ K, P k' x := by
  refine compact_uniform hK fun x hx => ?_
  apply (h x hx).filter_mono
  rw [nhds_prod_eq]
  exact Filter.prod_mono le_rfl nhdsWithin_le_nhds

lemma bounds_near {x z : ℝ} (hx : x ∈ inner) :
    ∀ᶠ q : (Params × ℝ) × ℝ in 𝓝 ((center,x),z), Bounds q.1.1 q.1.2 q.2 := by
  have h := safe_center x z
  have hf := (pd_smooth h.force_cd).continuousAt
  have hd := h.B_cd
  have hl := pd_smooth hd
  have hm := pd_smooth hl
  have hh := pd_smooth hm
  have hx' := abs_le.mpr hx
  have hx₂ := sq_le_sq.mpr (hx'.trans (le_abs_self _))
  norm_num [rad] at hx₂
  norm_num [inner,rad] at hx
  have hv : |uncurry (pd force) (center,x)| < 1/10 := by
    rw [uncurry,pd,force_deriv_center,abs_lt]
    constructor <;> nlinarith [hx.1,hx.2]
  have hr : uncurry B ((center,x),z) ∈ Ioo (-9/4) (-7/4) := by
    rw [uncurry,B_center]
    constructor <;> linarith [hx.1,hx.2]
  have H : |uncurry (pd B) ((center,x),z)| < 1 := by simp [uncurry,pd_center]
  have H₂ : |uncurry (pd (pd B)) ((center,x),z)| < 1 := by simp [uncurry,pd₂_center]
  have H₃ : |uncurry (pd (pd (pd B))) ((center,x),z)| < 1 := by simp [uncurry,pd₃_center]
  filter_upwards [h.near,(hf.abs.tendsto.comp
    (continuousAt_fst (p:=((center,x),z))).tendsto).eventually_lt_const hv,
    hd.continuousAt.tendsto.eventually_const_lt hr.1,hd.continuousAt.tendsto.eventually_lt_const hr.2,
    hl.continuousAt.abs.tendsto.eventually_lt_const H,hm.continuousAt.abs.tendsto.eventually_lt_const H₂,
    hh.continuousAt.abs.tendsto.eventually_lt_const H₃] with _ hp h1 h2 h3 h4 h5 h6
  exact ⟨hp,h1.le,⟨h2.le,h3.le⟩,h4.le,h5.le,h6.le⟩

lemma uniform_diff {Λ Ω : Type*} [TopologicalSpace Λ] [TopologicalSpace Ω]
    {k : Λ} {K : Set Ω} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) {f : Λ → Ω → ℝ}
    (h : ∀ x ∈ K, ContinuousAt (uncurry f) (k,x)) :
    ∀ᶠ k' in 𝓝 k, ∀ x ∈ K, |f k' x-f k x| < ε := by
  refine uniform_near hK fun x hx => ?_
  have hi : ContinuousAt (fun p : Λ × Ω => (k,p.2)) (k,x) := by fun_prop
  have h₁ := (h x hx).comp (f := fun p : Λ × Ω => (k,p.2)) hi
  have h₂ := ((h x hx).sub h₁).abs
  exact h₂.tendsto.eventually_lt_const (by simp [uncurry,hε])

lemma force_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ θ in 𝓝 center, ∀ x ∈ inner, |force θ x-force center x| < ε := by
  exact uniform_diff isCompact_Icc hε (fun x _ => (safe_center x 0).force_cd.continuousAt)

lemma stable_near : ∀ᶠ θ in 𝓝 center, Stable θ := by
  have H : ∀ᶠ θ in 𝓝 center, ∀ p ∈ square, Bounds θ p.1 p.2 := by
    refine uniform_near (isCompact_Icc.prod isCompact_Icc) fun p hp => ?_
    have hc : ContinuousAt (fun q : Params × Plane => ((q.1,q.2.1),q.2.2)) (center,p) := by fun_prop
    exact hc.tendsto.eventually (bounds_near hp.1)
  filter_upwards [H,force_uniform (show 0 < rad^2/10 by norm_num [rad])] with θ h h'
  exact ⟨fun x hx z hz => h (x,z) ⟨hx,hz⟩,h'⟩

variable {θ : Params} {x z t : ℝ}

lemma Safe.regular_b (p : Safe θ (axis t) z) :
    ContDiffAt ℝ (⊤ : ℕ∞) (uncurry (neck θ).b) (t,z) :=
  p.B_cd.comp (t,z) (f:=fun q : Plane => ((θ,axis q.1),q.2))
    (show ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Plane => ((θ,axis q.1),q.2)) (t,z) by
      unfold axis;fun_prop)

lemma Safe.regular_a (p : Safe θ (axis t) z) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Plane => (neck θ).a q.1) (t,z) :=
  p.force_cd.comp (t,z) (f:=fun q : Plane => (θ,axis q.1))
    (show ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Plane => (θ,axis q.1)) (t,z) by unfold axis;fun_prop)

lemma Safe.in_dome (p : Safe θ (axis t) z) (hz : 0 < z) : (t,z) ∈ (neck θ).dome := by
  rw [Neck.dome,mem_interior_iff_mem_nhds]
  have hi : ContinuousAt (fun q : Plane => ((θ,axis q.1),q.2)) (t,z) := by unfold axis;fun_prop
  filter_upwards [hi.tendsto.eventually p.near,
    (continuousAt_snd (p:=(t,z))).tendsto.eventually_const_lt hz] with q hq hv
  exact (contDiffAt_const (c:=2*rad)).mul
    ((hq.regular_a.div contDiffAt_snd hv.ne').add hq.regular_b)

namespace Stable

lemma safe (p : Stable θ) (hx : x ∈ inner) (hz : z ∈ inner) : Safe θ x z :=
  (p.1 _ hx _ hz).toSafe

lemma upper (p : Stable θ) (hx : x ∈ inner) : force θ x < rad/4 := by
  have hv := (abs_lt.mp (p.2 _ hx)).2
  rw [force_center] at hv
  have hx₂ := sq_le_sq.mpr ((abs_le.mpr hx).trans (le_abs_self _))
  have hg := mul_le_mul_of_nonneg_right (show 1-x ≤ 1+rad by linarith [hx.1]) (sq_nonneg x)
  norm_num [rad] at hv hx₂ hg ⊢
  linarith only [hv,hx₂,hg]

lemma lower (p : Stable θ) (hx : x ∈ inner) (h : rad/2 ≤ |x|) : 0 < force θ x := by
  have hv := (abs_lt.mp (p.2 _ hx)).1
  rw [force_center] at hv
  have hx₂ := sq_le_sq.mpr (show |rad/2| ≤ |x| by rwa [abs_of_pos (half_pos rad_pos)])
  have hg := mul_le_mul_of_nonneg_right (show 1-rad ≤ 1-x by linarith [hx.2]) (sq_nonneg x)
  norm_num [rad] at hv hx₂ hg
  linarith only [hv,hx₂,hg]

lemma entrance (p : Stable θ) : rad^2/2 < (neck θ).a 0 := by
  have hv := (abs_lt.mp (p.2 _ left_inner)).1
  rw [force_center] at hv
  change _ < force θ (axis 0)
  rw [axis_zero]
  norm_num [rad] at hv ⊢
  linarith only [hv]

lemma ok (p : Stable θ) : (neck θ).Ok := by
  have hb (t : ℝ) (ht : t ∈ T) (z : ℝ) (hz : z ∈ Ioc 0 (neck θ).top) :=
    p.1 _ (axis_mem ht) z (small_inner hz)
  refine ⟨mul_pos two_pos rad_pos,rad_pos,le_rfl,?_,?_,
    fun t ht z hz => (hb t ht z hz).in_dome hz.1,
    fun t ht z hz => (hb t ht z hz).regular_b,
    fun t ht z hz => (hb t ht z hz).range,
    fun t ht z hz => (hb t ht z hz).low,
    fun t ht z hz => (hb t ht z hz).mid,
    fun t ht z hz => (hb t ht z hz).high⟩
  · intro t ht
    exact (p.upper (axis_mem ht)).le.trans (by change rad/4 ≤ rad;linarith only [rad_pos])
  · intro t ht
    have h := p.1 _ (axis_mem ht) _ zero_inner
    have hd : HasDerivAt (neck θ).a (deriv (force θ) (axis t)*(2*rad)) t :=
      h.force_deriv.hasDerivAt.comp t (axis_deriv t)
    refine ⟨hd.differentiableAt,?_⟩
    rw [hd.deriv,abs_mul,abs_of_pos (mul_pos two_pos rad_pos)]
    change _ ≤ 2*rad/10
    linarith only [mul_le_mul_of_nonneg_right h.vary rad_pos.le]

end Stable

end I41.Finite
