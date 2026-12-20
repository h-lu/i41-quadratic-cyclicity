module

public import I41.Count.Curves

@[expose] public section

/-! Exact cancellation in the second variation at a fixed spatial
coordinate. No differentiation of a hit time is involved. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count

namespace Run
variable (u : Run) (t : ℝ)
def fraction := u.D t*u.F t/u.z t

lemma J₁_eq :
    u.J₁ t = u.J t*(u.U t+u.s.b*u.F t+u.z t*u.J t/u.D t) := by
  unfold J₁ K F; ring

namespace Valid
variable {u : Run} {t : ℝ}

lemma Fcont (p : u.Valid) : ContinuousOn u.F u.s.I := continuousOn_const.sub p.Jcont

lemma F' (p : u.Valid) (ht : t ∈ interior u.s.I) : HasDerivAt u.F (u.mass t) t :=
  ((p.J' t ht).const_sub 1).congr_deriv (neg_neg _)

lemma frac_cont (p : u.Valid) : ContinuousOn u.fraction u.s.I :=
  (p.Dcont.mul p.Fcont).div p.zcont (fun _ ht => (p.zpos ht).ne')

lemma frac_eq (p : u.Valid) (ht : t ∈ u.s.I) : u.fraction t*u.z t = u.D t*u.F t :=
  div_mul_cancel₀ _ (p.zpos ht).ne'

lemma V_eq (p : u.Valid) (ht : t ∈ u.s.I) :
    u.V t = u.s.A t+(1-u.fraction t)*u.z t := by
  have h := p.frac_eq ht
  unfold V D Arm.den
  unfold F D Arm.den at h
  linarith only [h]

lemma frac' (p : u.Valid) (ht : t ∈ interior u.s.I) :
    HasDerivAt u.fraction (((u.s.f t*u.s.b+u.s.j t)*u.fraction t+
      u.s.f t*(1-u.fraction t))/u.D t) t := by
  have hz := p.zpos (interior_subset ht)
  have hd := p.Dpos (interior_subset ht)
  refine (((p.D' ht).mul (p.F' ht)).div (p.z' ht) hz.ne').congr_deriv ?_
  simp only [Pi.mul_apply,mass,fraction,F]
  field_simp
  ring

lemma gap' (p : u.Valid) (ht : t ∈ interior u.s.I) :
    HasDerivAt u.gap (-(u.s.l₁ t*u.F t)) t := by
  have ht' : t ∈ Ioo 0 u.s.T := by rwa [← interior_Icc]
  refine ((p.U' t ht).sub ((p.ok.l_diff (interior_subset ht) ht'.1).mul
    (p.F' ht))).congr_deriv ?_
  rw [p.drift_eq ht];ring

set_option maxHeartbeats 1000000 in
lemma error' (p : u.Valid) (ht : t ∈ interior u.s.I) :
    HasDerivAt u.error (-(u.s.H₁ t+u.s.k t*u.s.H t)*u.V t*u.F t+
      u.s.l₁ t*u.J t*u.gap t) t := by
  have ht' : t ∈ Ioo 0 u.s.T := by rwa [← interior_Icc]
  have hs := interior_subset ht
  refine (((p.B' t ht).add ((p.ok.l_diff hs ht'.1).mul (p.J₁' t ht))).sub
    (((p.ok.H_diff hs ht'.1).mul (p.V' ht)).mul (p.F' ht))).congr_deriv ?_
  rw [p.drift_eq ht,u.s.j_eq ht'.1.ne',J₁_eq]
  have hf := p.ok.f_pos hs ht'.1
  have hd := p.Dpos hs
  simp only [Pi.mul_apply,Arm.H,V,mass,gap]
  field_simp
  ring

lemma gap_cont (p : u.Valid) {x y : ℝ} (hx : x ∈ u.s.I) (hy : y ∈ u.s.I)
    (hp : 0 < x) : ContinuousOn u.gap (Icc x y) :=
  (p.Ucont.mono (subspan hx hy)).sub
    ((show ContinuousOn u.s.l (Icc x y) from fun _ ht =>
      (p.ok.l_diff (subspan hx hy ht) (hp.trans_le ht.1)).continuousAt.continuousWithinAt).mul
        (p.Fcont.mono (subspan hx hy)))

lemma error_cont (p : u.Valid) {x y : ℝ} (hx : x ∈ u.s.I) (hy : y ∈ u.s.I)
    (hp : 0 < x) : ContinuousOn u.error (Icc x y) := by
  have H := subspan hx hy
  have hl : ContinuousOn u.s.l (Icc x y) := fun t ht =>
    (p.ok.l_diff (H ht) (hp.trans_le ht.1)).continuousAt.continuousWithinAt
  have hc : ContinuousOn u.s.H (Icc x y) := fun t ht =>
    (p.ok.H_diff (H ht) (hp.trans_le ht.1)).continuousAt.continuousWithinAt
  exact ((p.Bcont.mono H).add (hl.mul (p.J₁cont.mono H))).sub
    ((hc.mul (p.Vcont.mono H)).mul (p.Fcont.mono H))

end Valid
end Run

end I41.Count
