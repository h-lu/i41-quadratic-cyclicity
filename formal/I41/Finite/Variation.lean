module

public import I41.Finite.Neck
public import I41.Count.Closure

@[expose] public section

/-! First variation and the first two derivatives of the logarithm
of the transverse derivative of the finite transition. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Finite
open Lower I41.Count

namespace Neck
variable (s : Neck)
def J := dh s.path
def L (t h : ℝ) := log (s.J t h)
def U := dh s.L
def W := dh s.U

variable {s : Neck} {t h : ℝ}
namespace Passage

lemma near (p : s.Passage h) : ∀ᶠ x in 𝓝 h, s.Passage x :=
  (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds p.start)).mono fun _ hx => p.passage hx

lemma value (p : s.Passage h) (ht : t ∈ T) :
    s.path t h ∈ Ioc 0 s.top := p.band_pos ht (p.bounds _ ht)

lemma path_cont (p : s.Passage h) : ContinuousOn (fun x => s.path x h) T := p.graph.cont

lemma joint (p : s.Passage h) (ht : t ∈ T) : Joint T s.path t h := p.graph.joint ht

lemma joint_J (p : s.Passage h) (ht : t ∈ T) : Joint T s.J t h := (p.joint ht).param

lemma path_h (p : s.Passage h) (ht : t ∈ T) : HasDerivAt (s.path t) (s.J t h) h :=
  (((p.joint ht).smooth ht).differentiableAt (by simp)).hasDerivAt

lemma init (p : s.Passage h) : s.path 0 h = h := p.graph.init

lemma J_init (p : s.Passage h) : s.J 0 h = 1 := by
  have H : s.path 0 =ᶠ[𝓝 h] id := p.near.mono fun _ hx => hx.init
  exact H.deriv_eq.trans (hasDerivAt_id h).deriv

lemma J_cont (p : s.Passage h) : ContinuousOn (fun x => s.J x h) T :=
  fun _ ht => (p.joint_J ht).cont ht

lemma ode (p : s.Passage h) (ht : t ∈ interior T) :
    HasDerivAt (fun x => s.path x h) (s.rhs t (s.path t h)) t :=
  (p.graph.ode t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)

lemma J_t (p : s.Passage h) (ht : t ∈ interior T) :
    HasDerivAt (fun x => s.J x h) (s.first t (s.path t h)*s.J t h) t := by
  have H := interior_subset ht
  have hd := (p.joint H).time_param ht (y':=fun a => s.rhs t (s.path t a))
    (p.near.mono fun _ hx => hx.ode ht)
  exact hd.congr_deriv ((p.first_deriv H (p.value H)).comp h (p.path_h H)).deriv

lemma first_cont (p : s.Passage h) :
    ContinuousOn (fun x => s.first x (s.path x h)) T := by
  have h₁ : ContinuousOn (fun x => dh s.b x (s.path x h)) T := by
    intro x hx
    have hb : Joint univ s.b x (s.path x h) :=
      ⟨uncurry s.b,p.regular _ hx _ (p.value hx),Eventually.of_forall fun _ _ => rfl⟩
    have hh := (hb.param.joint_interior (by simp)).continuousAt
    exact hh.comp_continuousWithinAt (f:=fun v => (v,s.path v h)) (continuousWithinAt_id.prodMk (p.path_cont x hx))
  exact continuousOn_const.mul (((p.a_cont.neg).div (p.path_cont.pow 2)
    (fun _ ht => (sq_pos_of_pos (p.value ht).1).ne')).add h₁)

lemma first_negative (p : s.Passage h) (ht : t ∈ T) :
    s.first t (s.path t h) ≤ 0 := by
  have hz := (p.value ht).1
  have hv := (p.value ht).2.trans p.small
  have hf := (abs_le.mp (p.bound₁ _ ht _ (p.value ht))).2
  apply mul_nonpos_of_nonneg_of_nonpos p.forward.le
  rw [neg_div,neg_add_nonpos_iff,le_div_iff₀ (sq_pos_of_pos hz)]
  linarith only [mul_le_mul_of_nonneg_right hf (sq_nonneg (s.path t h)),
    mul_le_mul_of_nonneg_right hv hz.le,hz,(p.bounds _ ht).2]

lemma J_pos (p : s.Passage h) (ht : t ∈ T) : 0 < s.J t h := by
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0,zero_T⟩ p.first_cont
  let M := s.first x (s.path x h)
  let g (u : ℝ) := exp (M*u)
  have hG (u : ℝ) : HasDerivAt g (M*g u) u :=
    (((hasDerivAt_id' u).const_mul M).exp).congr_deriv (by unfold g;ring)
  have h : g t ≤ s.J t h := by
    refine linear_barrier (k:=0) (g:=fun v => s.J v h) ht.1
      (fun _ _ => (hG _).continuousAt.continuousWithinAt)
      (p.J_cont.mono (Icc_subset_Icc le_rfl ht.2)) ?_ ?_
    · simp [g,p.J_init]
    · intro v hv H
      have hi : v ∈ interior T := by
        rw [show T = Icc (0:ℝ) 1 by rfl,interior_Icc]
        exact ⟨hv.1,hv.2.trans_le ht.2⟩
      have hs := interior_subset hi
      have H₁ : M ≤ s.first v (s.path v h) := hmin hs
      refine ⟨_,_,hG v,p.J_t hi,?_⟩
      linarith only [mul_le_mul_of_nonneg_right H₁ (exp_pos (M*v)).le,
        mul_le_mul_of_nonpos_left H.le (p.first_negative hs)]
  exact (exp_pos _).trans_le h

lemma J_anti (p : s.Passage h) : AntitoneOn (fun x => s.J x h) T := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) p.J_cont
    (fun _ ht => (p.J_t ht).differentiableAt.differentiableWithinAt)
  intro x hx
  rw [(p.J_t hx).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (p.first_negative (interior_subset hx))
    (p.J_pos (interior_subset hx)).le

end Passage
end Neck

namespace Neck.Passage
variable {s : Neck} {t h : ℝ}

lemma L_joint (p : s.Passage h) (ht : t ∈ T) : Joint T s.L t h :=
  (p.joint_J ht).log ht (p.J_pos ht).ne'
lemma U_joint (p : s.Passage h) (ht : t ∈ T) : Joint T s.U t h :=
  (p.L_joint ht).param
lemma W_joint (p : s.Passage h) (ht : t ∈ T) : Joint T s.W t h :=
  (p.U_joint ht).param

lemma U_cont (p : s.Passage h) : ContinuousOn (fun x => s.U x h) T :=
  fun _ ht => (p.U_joint ht).cont ht

lemma W_cont (p : s.Passage h) : ContinuousOn (fun x => s.W x h) T :=
  fun _ ht => (p.W_joint ht).cont ht

lemma U_init (p : s.Passage h) : s.U 0 h = 0 := by
  have H : s.L 0 =ᶠ[𝓝 h] (fun _ => 0) :=
    p.near.mono fun _ hx => by rw [L,hx.J_init,log_one]
  exact H.deriv_eq.trans (hasDerivAt_const h _).deriv

lemma W_init (p : s.Passage h) : s.W 0 h = 0 := by
  have H : s.U 0 =ᶠ[𝓝 h] (fun _ => 0) := p.near.mono fun _ hx => hx.U_init
  exact H.deriv_eq.trans (hasDerivAt_const h _).deriv

lemma J_h (p : s.Passage h) (ht : t ∈ T) : HasDerivAt (s.J t) (s.J t h*s.U t h) h := by
  have H := (((p.joint_J ht).smooth ht).differentiableAt (by simp)).hasDerivAt
  have he : s.U t h = deriv (s.J t) h / s.J t h := (H.log (p.J_pos ht).ne').deriv
  rw [he,mul_div_cancel₀ _ (p.J_pos ht).ne'];exact H

lemma L_t (p : s.Passage h) (ht : t ∈ interior T) :
    HasDerivAt (fun v => s.L v h) (s.first t (s.path t h)) t := by
  have hp := (p.J_pos (interior_subset ht)).ne'
  exact ((p.J_t ht).log hp).congr_deriv (mul_div_cancel_right₀ _ hp)

lemma U_t (p : s.Passage h) (ht : t ∈ interior T) :
    HasDerivAt (fun v => s.U v h) (s.second t (s.path t h)*s.J t h) t := by
  have H := interior_subset ht
  have hd := (p.L_joint H).time_param ht (y':=fun a => s.first t (s.path t a))
    (p.near.mono fun _ hx => hx.L_t ht)
  exact hd.congr_deriv ((p.second_deriv H (p.value H)).comp h (p.path_h H)).deriv

lemma W_t (p : s.Passage h) (ht : t ∈ interior T) :
    HasDerivAt (fun v => s.W v h) (s.third t (s.path t h)*(s.J t h)^2+
      s.second t (s.path t h)*s.J t h*s.U t h) t := by
  have H := interior_subset ht
  have hd := (p.U_joint H).time_param ht (y':=fun a => s.second t (s.path t a)*s.J t a)
    (p.near.mono fun _ hx => hx.U_t ht)
  refine hd.congr_deriv ?_
  refine (((p.third_deriv H (p.value H)).comp h (p.path_h H)).mul (p.J_h H)).deriv.trans ?_
  simp only [comp_apply];ring

end Neck.Passage

end I41.Finite
