module

public import I41.Lower.Clock
public import I41.Lower.InnerIntegral

@[expose] public section

/-! Segment certificates in physical time. A closed concatenation crossing
the high section once has the period and multiplier used in the problem. -/
noncomputable section
open Set Filter Topology Real Function MeasureTheory

namespace I41.Lower.Plan

def region (d : Plan) : Set Plane := {p | 0 < p.2+d.B}
def mark (d : Plan) : Set Plane := {p | p.1 = 0 ∧ d.z p < 1}
def flight (d : Plan) (ρ : ℝ) := Ride (d.field ρ) d.region d.mark (d.corrected ρ)

variable {d : Plan} {ρ k s b t : ℝ} {S : Set Plane} {p : Plane} {I : ℝ}

lemma corrected_cont (d : Plan) (ρ : ℝ) : ContinuousOn (d.corrected ρ) d.region := by
  have hz : ContinuousOn d.z d.region := by
    unfold z
    fun_prop (disch := exact fun p hp => ne_of_gt hp)
  exact (d.field ρ).continuous_div.continuousOn.sub
    ((continuousOn_const.mul hz).mul (d.field ρ).continuous_eval.snd.continuousOn)

lemma closed_cost {γ : ℝ → Plane} {L : ℝ}
    (hmin : IsMinimalPeriodParam (d.field ρ) S γ L) (hs : S ⊆ d.region) :
    (∫ t in (0:ℝ)..L, d.corrected ρ (γ t)) = ∫ t in (0:ℝ)..L, (d.field ρ).div (γ t) := by
  have hm : ∀ t, 0 < (γ t).2 + d.B := by
    intro t
    exact hs (by rw [hmin.2.2.2.1]; exact mem_range_self t)
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t =>
    (hmin.2.1 t).continuousAt
  have hz : Continuous (fun t => d.z (γ t)) := continuous_const.div
    (hc.snd.add continuous_const) (fun t => (hm t).ne')
  let g := fun t => 3*d.z (γ t)*((d.field ρ).eval (γ t)).2
  have hg : Continuous g := (continuous_const.mul hz).mul
    ((d.field ρ).continuous_eval.comp hc).snd
  have he : ∀ t ∈ uIcc 0 L, HasDerivAt (fun u => 3*log ((γ u).2+d.B)) (g t) t := by
    intro t _
    have hy : HasDerivAt (fun u => (γ u).2) ((d.field ρ).eval (γ t)).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hmin.2.1 t)
    apply (((hy.add_const d.B).log (hm t).ne').const_mul 3).congr_deriv
    unfold g z
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt he (hg.intervalIntegrable 0 L)
  have hcl : γ L = γ 0 := by simpa using hmin.2.2.1 0
  rw [hcl,sub_self] at hi
  have hd := ((d.field ρ).continuous_div.comp hc).intervalIntegrable (μ := volume) 0 L
  change (∫ t in (0:ℝ)..L, ((d.field ρ).div ∘ γ) t - g t) = _
  rw [intervalIntegral.integral_sub hd (hg.intervalIntegrable _ _),hi,sub_zero]
  rfl

lemma flight.closed (h : d.flight ρ p p S I) (hm : p ∈ d.mark) (hi : I ≠ 0) :
    IsPeriodicOrbit (d.field ρ) S ∧ IsHyperbolic (d.field ρ) S ∧ S ∩ d.mark = {p} := by
  obtain ⟨hs,hq,γ,L,hmin,_,he⟩ := Ride.closed h hm
  rw [closed_cost hmin hs] at he
  refine ⟨isPeriodicOrbit_of_isMinimalPeriodParam hmin,?_,hq⟩
  rw [IsHyperbolic,floquetMultiplier_eq_exp_integral_div hmin,he]
  exact fun h' => hi (exp_eq_exp.mp (h'.trans exp_zero.symm))

def armPoint (d : Plan) (k s ρ b t : ℝ) :=
  d.innerPoint ρ (s*t) (d.armHeight k s ρ b t)
def armTime (d : Plan) (k s ρ b t : ℝ) :=
  s*d.innerClock ρ (s*t) (d.armHeight k s ρ b t)
def armImage (d : Plan) (k s ρ b : ℝ) := d.armPoint k s ρ b '' T

namespace Transit

lemma height_pos (_h : d.Transit k s ρ b) (hk : 0 < k) (hρ : 0 < ρ) (t : ℝ) :
    0 < d.armHeight k s ρ b t := d.eta_pos hk hρ _ _

lemma point_mem (h : d.Transit k s ρ b) (hk : 0 < k) (hρ : 0 < ρ) (t : ℝ) :
    d.armPoint k s ρ b t ∈ d.region := d.inner_domain hρ (h.height_pos hk hρ t) _

lemma avoids (h : d.Transit k s ρ b) (hk : 0 < k) (hρ : 0 < ρ) (hs : s ≠ 0) {t : ℝ}
    (ht : 0 < t) : d.armPoint k s ρ b t ∉ d.mark := by
  intro he
  have hn := div_ne_zero (mul_ne_zero hs ht.ne') (mul_pos hρ (h.height_pos hk hρ t)).ne'
  exact hn he.1

lemma time_cont (h : d.Transit k s ρ b) (hρ : 0 < ρ) :
    ContinuousOn (d.armTime k s ρ b) T := by
  have hh := h.height_continuous hρ
  have hd := h.den_continuous hρ
  unfold armTime innerClock
  fun_prop (disch := exact fun t ht => (h.pos t ht).ne')

lemma height_derivative (h : d.Transit k s ρ b) (hk : 0 < k) (hρ : 0 < ρ) (ht : t ∈ T) :
    HasDerivWithinAt (d.armHeight k s ρ b)
      (s*(d.armHeight k s ρ b t * (d.R ρ (s*t) (d.armHeight k s ρ b t) /
        d.D ρ (s*t) (d.armHeight k s ρ b t)))) T t := by
  have hg := (d.guard_deriv k (s*t)).comp t ((hasDerivAt_id' t).const_mul s)
  have hy := (height_deriv hρ _).comp_hasDerivWithinAt t (h.regular.ode t ht)
  apply (hg.hasDerivWithinAt.mul hy).congr_deriv
  change _ = s * (d.eta k ρ (s*t) (d.arm k s ρ b t) * (d.R ρ (s*t)
    (d.eta k ρ (s*t) (d.arm k s ρ b t)) / d.D ρ (s*t) (d.eta k ρ (s*t) (d.arm k s ρ b t))))
  rw [← d.eta_rate hk hρ]
  simp only [comp_apply,centralEq]
  ring

lemma point_ode (h : d.Transit k s ρ b) (hk : 0 < k) (hρ : 0 < ρ) (ht : t ∈ T) :
    HasDerivWithinAt (d.armPoint k s ρ b)
      (d.armTime k s ρ b t • (d.field ρ).eval (d.armPoint k s ρ b t)) T t := by
  have hw := h.height_pos hk hρ t
  have hd := h.pos t ht
  have hy := h.height_derivative hk hρ ht
  have hx := ((hasDerivAt_id' t).const_mul s).hasDerivWithinAt (s := T)
  have h₁ := hx.div (hy.const_mul ρ) (mul_pos hρ hw).ne'
  have h₂ := ((hasDerivWithinAt_const t T (1:ℝ)).div (hy.const_mul (ρ^2))
    (mul_pos (sq_pos_of_pos hρ) hw).ne').sub_const d.B
  apply (h₁.prodMk h₂).congr_deriv
  rw [armTime,mul_smul,armPoint,d.inner_eval hρ hw hd]
  apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp; ring

lemma cost_eq (d : Plan) {k s ρ b : ℝ} (h : d.Transit k s ρ b) (hk : 0 < k) (hρ : 0 < ρ) :
    (∫ t in (0:ℝ)..1, d.armTime k s ρ b t * d.corrected ρ (d.armPoint k s ρ b t)) =
      d.armIntegral k s ρ b := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  change d.armTime k s ρ b t * d.corrected ρ (d.armPoint k s ρ b t) = d.armDensity k s ρ b t
  rw [armTime,armPoint,mul_assoc,d.inner_corrected hρ (h.height_pos hk hρ t) (h.pos t ht)]
  rfl

lemma outgoing_flight (h : d.Transit k s ρ b) (hk : 0 < k) (hρ : 0 < ρ) (hs : s < 0) :
    d.flight ρ (d.armPoint k s ρ b 0) (d.armPoint k s ρ b 1)
      (d.armImage k s ρ b) (d.armIntegral k s ρ b) := by
  rw [← cost_eq d h hk hρ]
  apply ride_of_param (d.corrected_cont ρ) (h.time_cont hρ) _ (fun t _ => h.point_mem hk hρ t)
    (fun _ ht => h.point_ode hk hρ ht) (fun _ ht => h.avoids hk hρ hs.ne ht.1)
  exact fun t ht => mul_pos_of_neg_of_neg hs (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hρ) (h.height_pos hk hρ t)) (h.pos t ht))

lemma incoming_flight (h : d.Transit k s ρ b) (hk : 0 < k) (hρ : 0 < ρ) (hs : 0 < s) :
    d.flight ρ (d.armPoint k s ρ b 1) (d.armPoint k s ρ b 0)
      (d.armImage k s ρ b) (-d.armIntegral k s ρ b) := by
  rw [← cost_eq d h hk hρ]
  apply ride_of_negative (d.corrected_cont ρ) (h.time_cont hρ) _ (fun t _ => h.point_mem hk hρ t)
    (fun _ ht => h.point_ode hk hρ ht) (fun _ ht => h.avoids hk hρ hs.ne' ht.1)
  exact fun t ht => mul_neg_of_pos_of_neg hs (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hρ) (h.height_pos hk hρ t)) (h.pos t ht))

end Transit
end I41.Lower.Plan
