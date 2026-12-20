module

public import I41.Finite.Flow
public import I41.Count.Calculus

@[expose] public section

/-! Scalar form of the finite passage. The independent variable
t ∈ [0,1] traverses the horizontal interval of length c. The variable
z is the positive distance below the horizontal nullcline. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Finite
open Lower I41.Count

structure Neck where
  c : ℝ
  top : ℝ
  a : ℝ → ℝ
  b : RHS

namespace Neck
variable (s : Neck)
def rhs (t z : ℝ) := s.c*(s.a t/z+s.b t z)
def first (t z : ℝ) := s.c*(-s.a t/z^2+dh s.b t z)
def second (t z : ℝ) := s.c*(2*s.a t/z^3+dh (dh s.b) t z)
def third (t z : ℝ) := s.c*(-6*s.a t/z^4+dh (dh (dh s.b)) t z)
def path (t h : ℝ) := solve s.rhs h t
def exit := s.path 1
def dome := interior {p : Plane | ContDiffAt ℝ (⊤ : ℕ∞) (uncurry s.rhs) p}
def domain := {q : ℝ × Plane | q.2 ∈ s.dome}
def input := Ioo (s.a 0/4) (s.a 0)
def Passing := ∀ t ∈ T, 0 < s.a t
def band (t : ℝ) := Icc (s.a t/4) (s.a t)

structure Ok : Prop where
  forward : 0 < s.c
  pos : 0 < s.top
  small : s.top ≤ 1/100
  height : ∀ t ∈ T, s.a t ≤ s.top
  speed : ∀ t ∈ T, DifferentiableAt ℝ s.a t ∧ |deriv s.a t| ≤ s.c/10
  smooth : ∀ t ∈ T, ∀ z ∈ Ioc 0 s.top, (t,z) ∈ s.dome
  regular : ∀ t ∈ T, ∀ z ∈ Ioc 0 s.top, ContDiffAt ℝ (⊤ : ℕ∞) (uncurry s.b) (t,z)
  range : ∀ t ∈ T, ∀ z ∈ Ioc 0 s.top, s.b t z ∈ Icc (-9/4) (-7/4)
  bound₁ : ∀ t ∈ T, ∀ z ∈ Ioc 0 s.top, |dh s.b t z| ≤ 1
  bound₂ : ∀ t ∈ T, ∀ z ∈ Ioc 0 s.top, |dh (dh s.b) t z| ≤ 1
  bound₃ : ∀ t ∈ T, ∀ z ∈ Ioc 0 s.top, |dh (dh (dh s.b)) t z| ≤ 1

structure Open : Prop extends s.Ok where
  passing : s.Passing

lemma smooth_lift : Smooth (fun _ : ℝ => s.rhs) s.domain := by
  have ho : IsOpen s.dome := isOpen_interior
  refine ⟨ho.preimage continuous_snd,?_⟩
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry s.rhs) s.dome :=
    fun _ hp => (show ContDiffAt ℝ (⊤ : ℕ∞) (uncurry s.rhs) _ from
      interior_subset hp).contDiffWithinAt
  exact hc.comp contDiffOn_snd (fun _ hp => hp)

structure Passage (h : ℝ) : Prop extends s.Open where
  start : h ∈ s.input
  graph : Graph (fun _ : ℝ => s.rhs) s.domain 0 h (solve s.rhs h)
  bounds : ∀ t ∈ T, s.path t h ∈ s.band t

variable {s : Neck} {t v h : ℝ}
namespace Ok

lemma a_cont (p : s.Ok) : ContinuousOn s.a T :=
  fun _ ht => (p.speed _ ht).1.continuousAt.continuousWithinAt

lemma smooth_b (p : s.Ok) (ht : t ∈ T) (hv : v ∈ Ioc 0 s.top) :
    ContDiffAt ℝ (⊤ : ℕ∞) (s.b t) v :=
  (p.regular _ ht _ hv).comp v
    (show ContDiffAt ℝ (⊤ : ℕ∞) (fun x => (t,x)) v by fun_prop)

lemma first_deriv (p : s.Ok) (ht : t ∈ T) (hv : v ∈ Ioc 0 s.top) :
    HasDerivAt (s.rhs t) (s.first t v) v := by
  have hB := ((p.smooth_b ht hv).differentiableAt (by simp)).hasDerivAt
  refine ((((hasDerivAt_const v (s.a t)).div (hasDerivAt_id' v) hv.1.ne').add hB).const_mul s.c).congr_deriv ?_
  simp only [first,dh];ring

lemma second_deriv (p : s.Ok) (ht : t ∈ T) (hv : v ∈ Ioc 0 s.top) :
    HasDerivAt (s.first t) (s.second t v) v := by
  have hB : HasDerivAt (dh s.b t) (dh (dh s.b) t v) v :=
    (((p.smooth_b ht hv).derivWithin (m:=(⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)).hasDerivAt
  have hp := hv.1
  refine ((((hasDerivAt_const v (-s.a t)).div ((hasDerivAt_id' v).pow 2)
    (sq_pos_of_pos hp).ne').add hB).const_mul s.c).congr_deriv ?_
  simp only [second,Pi.pow_apply];field_simp;ring

lemma third_deriv (p : s.Ok) (ht : t ∈ T) (hv : v ∈ Ioc 0 s.top) :
    HasDerivAt (s.second t) (s.third t v) v := by
  have hB : HasDerivAt (dh (dh s.b) t) (dh (dh (dh s.b)) t v) v :=
    ((((p.smooth_b ht hv).derivWithin (m:=(⊤ : ℕ∞)) (by simp)).derivWithin
      (m:=(⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)).hasDerivAt
  have hp := hv.1
  refine ((((hasDerivAt_const v (2*s.a t)).div ((hasDerivAt_id' v).pow 3)
    (pow_pos hp 3).ne').add hB).const_mul s.c).congr_deriv ?_
  simp only [third,Pi.pow_apply];field_simp;ring

end Ok
end Neck

namespace Neck
variable {s : Neck} {t v h : ℝ}
namespace Open

lemma band_pos (p : s.Open) (ht : t ∈ T) {z : ℝ} (hz : z ∈ s.band t) : z ∈ Ioc 0 s.top :=
  ⟨(div_pos (p.passing _ ht) (by norm_num)).trans_le hz.1,hz.2.trans (p.height _ ht)⟩

lemma lower_rate (p : s.Open) (ht : t ∈ T) :
    deriv s.a t/4 < s.rhs t (s.a t/4) := by
  have hp := p.passing t ht
  have hl : s.a t/4 ∈ Ioc 0 s.top :=
    ⟨by positivity,le_trans (by linarith only [hp]) (p.height _ ht)⟩
  rw [rhs,show s.a t/(s.a t/4) = 4 by field_simp]
  linarith only [mul_le_mul_of_nonneg_left (p.range _ ht _ hl).1 p.forward.le,
    (abs_le.mp (p.speed _ ht).2).2,p.forward]

lemma upper_rate (p : s.Open) (ht : t ∈ T) : s.rhs t (s.a t) < deriv s.a t := by
  have hp := p.passing t ht
  rw [rhs,div_self hp.ne']
  linarith only [mul_le_mul_of_nonneg_left (p.range _ ht _ ⟨hp,p.height _ ht⟩).2 p.forward.le,
    (abs_le.mp (p.speed _ ht).2).1,p.forward]

lemma invariant (p : s.Open) (hh : h ∈ s.input) {f : RHS} {u : ℝ → ℝ} (q : Sol f h u)
    (hf : ∀ t ∈ T, ∀ z ∈ s.band t, f t z = s.rhs t z) (ht : t ∈ T) :
    u t ∈ s.band t := by
  have hs := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  have hd (x : ℝ) (hx : x ∈ Ioo 0 t) :
      x ∈ T ∧ HasDerivAt u (f x (u x)) x := by
    have hi : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,hx.2.trans_le ht.2⟩
    exact ⟨Ioo_subset_Icc_self hi,(q.ode x (Ioo_subset_Icc_self hi)).hasDerivAt
      (Icc_mem_nhds hi.1 hi.2)⟩
  constructor
  · have H : ContinuousOn (fun x => s.a x/4) T := p.a_cont.div_const _
    refine contact ht.1 (H.mono hs) (q.cont.mono hs) (by rw [q.init];exact hh.1) ?_
    intro x hx he
    obtain ⟨hx',hd'⟩ := hd x hx
    have h₁ : s.a x/4 ≤ s.a x := by linarith only [p.passing _ hx']
    rw [← he,hf _ hx' _ (left_mem_Icc.mpr h₁)] at hd'
    exact ⟨_,_,(p.speed _ hx').1.hasDerivAt.div_const _,hd',p.lower_rate hx'⟩
  · refine contact ht.1 (q.cont.mono hs) (p.a_cont.mono hs) (by rw [q.init];exact hh.2) ?_
    intro x hx he
    obtain ⟨hx',hd'⟩ := hd x hx
    have h₁ : s.a x/4 ≤ s.a x := by linarith only [p.passing _ hx']
    rw [he,hf _ hx' _ (right_mem_Icc.mpr h₁)] at hd'
    exact ⟨_,_,hd',(p.speed _ hx').1.hasDerivAt,p.upper_rate hx'⟩

theorem passage (p : s.Open) (hh : h ∈ s.input) : s.Passage h := by
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0,zero_T⟩ p.a_cont
  let w := (s.top+s.a t/4)/2
  let r := (s.top-s.a t/4)/2
  have hp := p.passing _ ht
  have hr : 0 ≤ r := by unfold r;linarith only [p.height _ ht,hp]
  have hs (x : ℝ) (hx : x ∈ T) (z : ℝ) (hz : z ∈ s.band x) : dist z w ≤ r := by
    rw [Real.dist_eq,abs_le]
    have H : s.a t ≤ s.a x := hmin hx
    unfold w r
    constructor <;> linarith only [H,hz.1,hz.2,p.height _ hx]
  have hn : ∀ q ∈ tube (fun _ => w) r, Nice s.rhs q := by
    intro q hq
    have hv : q.2 ∈ Ioc 0 s.top := by
      have H : dist q.2 w ≤ r := hq.2
      rw [Real.dist_eq,abs_le] at H
      unfold w r at H
      constructor <;> linarith only [H.1,H.2,hp]
    exact s.smooth_lift.nice (k:=0) (p.smooth _ hq.1 _ hv)
  obtain ⟨u,hu⟩ := cut_exists hr continuousOn_const hn h
  have he : ∀ x ∈ T, ∀ z ∈ s.band x, cut s.rhs (fun _ => w) r x z = s.rhs x z := by
    intro x hx z hz
    exact congrArg (s.rhs x) (clip_self (hs x hx z hz))
  have hb (x : ℝ) (hx : x ∈ T) := p.invariant hh hu he hx
  have hg : Graph (fun _ : ℝ => s.rhs) s.domain 0 h u := by
    refine ⟨⟨hu.init,fun x hx => (hu.ode _ hx).congr_deriv (he x hx _ (hb x hx))⟩,
      s.smooth_lift,fun x hx => p.smooth x hx _ (p.band_pos hx (hb x hx))⟩
  refine ⟨p,hh,hg.canonical,?_⟩
  intro x hx
  rw [path,hg.regular.solve_eq hx]
  exact hb x hx

end Open
end Neck

end I41.Finite
