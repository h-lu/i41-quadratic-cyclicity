module

public import I41.Count.Trajectory

@[expose] public section

/-! Closed equations for the variations at a fixed horizontal coordinate.
The weight r implements differentiation in a common input variable. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count

def Deform (s : Arm) (Z : Family) (r : ℝ → ℝ) (h : ℝ) : Prop :=
  ∀ᶠ x in 𝓝 h, Slice s Z x ∧ ContDiffAt ℝ (⊤ : ℕ∞) r x ∧ r x < 0

def J (r : ℝ → ℝ) (Z : Family) (t h : ℝ) := -along r (fun u x => log (Z u x)) t h
def J₁ (r : ℝ → ℝ) (Z : Family) := along r (J r Z)
def moment (s : Arm) (Z : Family) (r : ℝ → ℝ) (t h : ℝ) :=
  log (J r Z t h)+log (denom s Z t h)-s.b*log (Z t h)
def U (s : Arm) (Z : Family) (r : ℝ → ℝ) (t h : ℝ) := along r (moment s Z r) t h-s.b
def B₁ (s : Arm) (Z : Family) (r : ℝ → ℝ) := along r (U s Z r)

variable {s : Arm} {Z : Family} {r : ℝ → ℝ} {t h : ℝ}

namespace Deform

lemma near (p : Deform s Z r h) : ∀ᶠ x in 𝓝 h, Deform s Z r x :=
  eventually_eventually_nhds.mpr p
lemma slice (p : Deform s Z r h) : Slice s Z h := p.self_of_nhds.1
lemma smooth (p : Deform s Z r h) : ContDiffAt ℝ (⊤ : ℕ∞) r h := p.self_of_nhds.2.1
lemma neg (p : Deform s Z r h) : r h < 0 := p.self_of_nhds.2.2
lemma ok (p : Deform s Z r h) : s.Ok := p.slice.flight.ok

lemma J_eq (p : Deform s Z r h) (ht : t ∈ s.I) : J r Z t h = -r h * dh Z t h / Z t h := by
  have hd := ((p.slice.joint _ ht).smooth ht).differentiableAt (by simp)
  have he := (hd.hasDerivAt.log (p.slice.pos ht).ne').deriv
  simp only [J,along,dh,he]
  ring

lemma J_pos (p : Deform s Z r h) (ht : t ∈ s.I) : 0 < J r Z t h := by
  rw [p.J_eq ht]
  exact div_pos (mul_pos (neg_pos.mpr p.neg) (p.slice.increasing t ht)) (p.slice.pos ht)

lemma J_joint (p : Deform s Z r h) (ht : t ∈ s.I) : Joint s.I (J r Z) t h :=
  (((p.slice.joint _ ht).log ht (p.slice.pos ht).ne').weighted p.smooth).neg

lemma moment_joint (p : Deform s Z r h) (ht : t ∈ s.I) : Joint s.I (moment s Z r) t h :=
  (((p.J_joint ht).log ht (p.J_pos ht).ne').add
    ((p.slice.jointD ht).log ht (p.slice.D_pos ht).ne')).sub
    ((Joint.left (contDiffAt_const (c := s.b))).mul
      ((p.slice.joint _ ht).log ht (p.slice.pos ht).ne'))

lemma U_joint (p : Deform s Z r h) (ht : t ∈ s.I) : Joint s.I (U s Z r) t h :=
  ((p.moment_joint ht).weighted p.smooth).sub (Joint.left (contDiffAt_const (c := s.b)))

lemma B_joint (p : Deform s Z r h) (ht : t ∈ s.I) : Joint s.I (B₁ s Z r) t h :=
  (p.U_joint ht).weighted p.smooth

lemma z_h (p : Deform s Z r h) (ht : t ∈ s.I) :
    HasDerivAt (Z t) (-(Z t h * J r Z t h)/r h) h := by
  apply (((p.slice.joint t ht).smooth ht).differentiableAt (by simp)).hasDerivAt.congr_deriv
  rw [p.J_eq ht,dh]
  have hz := p.slice.pos ht
  have hr := p.neg.ne
  field_simp

lemma D_h (p : Deform s Z r h) (ht : t ∈ s.I) :
    HasDerivAt (denom s Z t) (-(Z t h * J r Z t h)/r h) h :=
  (p.z_h ht).add_const _

lemma J_h (p : Deform s Z r h) (ht : t ∈ s.I) :
    HasDerivAt (J r Z t) (J₁ r Z t h / r h) h := by
  apply (((p.J_joint ht).smooth ht).differentiableAt (by simp)).hasDerivAt.congr_deriv
  rw [J₁,along,dh,mul_div_cancel_left₀ _ p.neg.ne]

lemma J₁_eq (p : Deform s Z r h) (ht : t ∈ s.I) :
    J₁ r Z t h = J r Z t h*(U s Z r t h+s.b+
      J r Z t h*(Z t h/denom s Z t h-s.b)) := by
  have hj := p.J_pos ht
  have hd := p.slice.D_pos ht
  have hz := p.slice.pos ht
  have hr := p.neg.ne
  have hh : HasDerivAt (moment s Z r t) _ h :=
    (((p.J_h ht).log hj.ne').add ((p.D_h ht).log hd.ne')).sub
      (((p.z_h ht).log hz.ne').const_mul s.b)
  rw [U,along,dh,hh.deriv]
  field_simp
  ring

lemma J_t (p : Deform s Z r h) (ht : t ∈ interior s.I) :
    HasDerivAt (fun x => J r Z x h)
      (-(s.f t*Z t h*J r Z t h/(denom s Z t h)^2)) t := by
  have hi := interior_subset ht
  have hg := ((p.slice.joint _ hi).log hi (p.slice.pos hi).ne').time_along ht r
    (y' := fun x => s.k t+s.f t/denom s Z t x)
    (p.near.mono fun _ hx => hx.slice.flight.log_z ht)
  have hd := p.slice.D_pos hi
  have hr := p.neg.ne
  have he := (((hasDerivAt_const h (s.f t)).div (p.D_h hi) hd.ne').const_add (s.k t)).deriv
  apply hg.neg.congr_deriv
  simp only [Pi.div_apply] at he
  rw [he]
  field_simp
  ring

lemma moment_t (p : Deform s Z r h) (ht : t ∈ interior s.I) :
    HasDerivAt (fun x => moment s Z r x h)
      ((1-s.b)*s.k t+s.j t/denom s Z t h) t := by
  have hi := interior_subset ht
  have hj := p.J_pos hi
  have hd := p.slice.D_pos hi
  have hD : HasDerivAt (fun x => denom s Z x h)
      (s.k t*denom s Z t h + s.f t*(Z t h/denom s Z t h+s.b)+s.j t) t :=
    p.slice.flight.D_deriv ht
  have hZ : HasDerivAt (fun x => log (Z x h)) (s.k t+s.f t/denom s Z t h) t :=
    p.slice.flight.log_z ht
  apply ((((p.J_t ht).log hj.ne').add (hD.log hd.ne')).sub (hZ.const_mul s.b)).congr_deriv
  field_simp
  ring

lemma U_t (p : Deform s Z r h) (ht : t ∈ interior s.I) :
    HasDerivAt (fun x => U s Z r x h)
      (s.j t*Z t h*J r Z t h/(denom s Z t h)^2) t := by
  have hi := interior_subset ht
  have hg := (p.moment_joint hi).time_along ht r
    (y' := fun x => (1-s.b)*s.k t+s.j t/denom s Z t x)
    (p.near.mono fun _ hx => hx.moment_t ht)
  have hd := p.slice.D_pos hi
  have hr := p.neg.ne
  have he := (((hasDerivAt_const h (s.j t)).div (p.D_h hi) hd.ne').const_add ((1-s.b)*s.k t)).deriv
  apply (hg.sub_const s.b).congr_deriv
  simp only [Pi.div_apply] at he
  rw [he]
  field_simp
  ring

end Deform

def K (s : Arm) (Z : Family) (r : ℝ → ℝ) (t h : ℝ) :=
  U s Z r t h+s.b-J r Z t h*(1+s.b-Z t h/denom s Z t h)

lemma Deform.K_eq (p : Deform s Z r h) (ht : t ∈ s.I) :
    J₁ r Z t h = J r Z t h*(K s Z r t h+J r Z t h) := by
  rw [p.J₁_eq ht,K]
  ring

lemma Deform.B_t (p : Deform s Z r h) (ht : t ∈ interior s.I) :
    HasDerivAt (fun x => B₁ s Z r x h)
      (s.j t*Z t h*J r Z t h/(denom s Z t h)^2*
        (K s Z r t h+2*Z t h*J r Z t h/denom s Z t h)) t := by
  have hi := interior_subset ht
  have hg := (p.U_joint hi).time_along ht r
    (y' := fun x => s.j t*Z t x*J r Z t x/(denom s Z t x)^2)
    (p.near.mono fun _ hx => hx.U_t ht)
  have hd := p.slice.D_pos hi
  have hr := p.neg.ne
  have he : HasDerivAt (fun x => s.j t*Z t x*J r Z t x/(denom s Z t x)^2) _ h :=
    (((p.z_h hi).const_mul (s.j t)).mul (p.J_h hi)).div ((p.D_h hi).pow 2) (pow_ne_zero _ hd.ne')
  apply hg.congr_deriv
  rw [he.deriv,p.K_eq hi]
  simp only [Pi.mul_apply]
  field_simp
  ring

lemma Deform.J₁_t (p : Deform s Z r h) (ht : t ∈ interior s.I) :
    HasDerivAt (fun x => J₁ r Z x h)
      (-(s.f t*Z t h*J r Z t h/(denom s Z t h)^2)*
        (K s Z r t h+2*Z t h*J r Z t h/denom s Z t h)) t := by
  have hi := interior_subset ht
  have hg := (p.J_joint hi).time_along ht r
    (y' := fun x => -(s.f t*Z t x*J r Z t x/(denom s Z t x)^2))
    (p.near.mono fun _ hx => hx.J_t ht)
  have hd := p.slice.D_pos hi
  have hr := p.neg.ne
  have he : HasDerivAt (fun x => -(s.f t*Z t x*J r Z t x/(denom s Z t x)^2)) _ h :=
    ((((p.z_h hi).const_mul (s.f t)).mul (p.J_h hi)).div
      ((p.D_h hi).pow 2) (pow_ne_zero _ hd.ne')).neg
  apply hg.congr_deriv
  rw [he.deriv,p.K_eq hi]
  simp only [Pi.mul_apply,Pi.pow_apply]
  field_simp
  ring

lemma Deform.log_variation (p : Deform s Z r h) (ht : t ∈ s.I) :
    HasDerivAt (fun x => log (Z t x)+log (J r Z t x)) (K s Z r t h/r h) h := by
  have hz := p.slice.pos ht
  have hj := p.J_pos ht
  refine (((p.z_h ht).log hz.ne').add ((p.J_h ht).log hj.ne')).congr_deriv ?_
  rw [p.K_eq ht]
  field_simp
  ring

lemma Deform.K_joint (p : Deform s Z r h) (ht : t ∈ s.I) : ContDiffAt ℝ (⊤ : ℕ∞) (K s Z r t) h :=
  (((p.U_joint ht).smooth ht).add contDiffAt_const).sub
    (((p.J_joint ht).smooth ht).mul (contDiffAt_const.sub
      (((p.slice.joint _ ht).smooth ht).div ((p.slice.jointD ht).smooth ht) (p.slice.D_pos ht).ne')))

def K₁ (s : Arm) (Z : Family) (r : ℝ → ℝ) (t h : ℝ) :=
  B₁ s Z r t h-J₁ r Z t h*(1+s.b-Z t h/denom s Z t h)-
    Z t h*(J r Z t h)^2*s.A t/(denom s Z t h)^2

lemma Deform.K_h (p : Deform s Z r h) (ht : t ∈ s.I) :
    HasDerivAt (K s Z r t) (K₁ s Z r t h / r h) h := by
  have hu : HasDerivAt (U s Z r t) (B₁ s Z r t h / r h) h := by
    refine (((p.U_joint ht).smooth ht).differentiableAt (by simp)).hasDerivAt.congr_deriv ?_
    rw [B₁,along,dh,mul_div_cancel_left₀ _ p.neg.ne]
  have hd := p.slice.D_pos ht
  have hr := p.neg.ne
  apply ((hu.add_const s.b).sub ((p.J_h ht).mul
    (((p.z_h ht).div (p.D_h ht) hd.ne').const_sub (1+s.b)))).congr_deriv
  simp only [K₁,Pi.div_apply]
  field_simp
  unfold denom
  ring

end I41.Count
