module

public import I41.Lower.OuterTracking

@[expose] public section

/-! Reconstruction of the exterior trajectory and its positive clock. -/
noncomputable section
open Set Filter Topology Real Function MeasureTheory
namespace I41.Lower.Plan
open Line

def Wdot (d : Plan) (ρ : ℝ) (p v : Plane) :=
  ((1-2*d.psi p.1 p.2*d.z p)*v.2 - p.1*v.1) * d.z p^2 / ρ^2

variable {d : Plan} {ρ t x y : ℝ} {p u v : Plane}

lemma Wdot_deriv {X Y : ℝ → ℝ} {a b : ℝ}
    (hX : HasDerivWithinAt X a T t) (hY : HasDerivWithinAt Y b T t)
    (hm : (X t,Y t) ∈ d.region) (ρ : ℝ) :
    HasDerivWithinAt (fun t => d.W ρ (X t,Y t)) (d.Wdot ρ (X t,Y t) (a,b)) T t := by
  have hn : Y t+d.B ≠ 0 := ne_of_gt hm
  have hu := hY.sub (((hX.pow 2).sub_const d.c).div_const 2)
  have hz := (hasDerivWithinAt_const t T (1:ℝ)).div (hY.add_const d.B) hn
  apply ((hu.mul (hz.pow 2)).div_const (ρ^2)).congr_deriv
  simp only [Wdot,psi,z,Pi.sub_apply,Pi.div_apply,Pi.pow_apply]
  simp only [div_eq_mul_inv,← inv_pow]
  ring

lemma Wdot_smul (d : Plan) (ρ r : ℝ) (p v : Plane) :
    d.Wdot ρ p (r • v) = r*d.Wdot ρ p v := by
  simp only [Wdot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma Wdot_unique (hρ : 0 < ρ) (hz : d.z p ≠ 0) (hn : 1-2*d.psi p.1 p.2*d.z p ≠ 0)
    (hx : u.1 = v.1) (hw : d.Wdot ρ p u = d.Wdot ρ p v) : u = v := by
  apply Prod.ext hx
  unfold Wdot at hw
  have he := mul_right_cancel₀ (pow_ne_zero 2 hz)
    ((div_left_inj₀ (pow_ne_zero 2 hρ.ne')).mp hw)
  rw [hx] at he
  exact mul_left_cancel₀ hn (sub_left_inj.mp he)

lemma Wdot_field (d : Plan) (hρ : 0 < ρ) (p : Plane) :
    d.Wdot ρ p ((d.field ρ).eval p) =
      2*((1+d.g*ρ)*p.1-d.z p*((d.field ρ).eval p).2)*d.W ρ p +
        d.z p^2*d.forcing ρ p.1 p.2 := by
  rcases p with ⟨X,Y⟩
  simp only [Wdot,W]
  field_simp
  linear_combination d.z (X,Y)^2 * d.drift ρ X Y

lemma Wdot_outer (ht : t ∈ openI) (hρ : 0 < ρ) (hr : 0 < rad ρ (ρ*X t) y) :
    d.Wdot ρ (d.outerPoint ρ t y) ((d.field ρ).eval (d.outerPoint ρ t y)) =
      d.V ρ t (ρ*X t) y := by
  rw [Wdot_field d hρ,d.outer_W ht hρ hr]
  change 2*((1+d.g*ρ)*X t-d.z (d.outerPoint ρ t y)*
    ((d.field ρ).eval (d.outerPoint ρ t y)).2)*y +
    d.z (d.outerPoint ρ t y)^2*d.forcing ρ (X t) (d.outerPoint ρ t y).2 = _
  rw [d.outer_M ht,d.outer_forcing ht,V]
  ring

lemma pace_F (ht : t ∈ openI) (h : d.Regular ρ t (ρ*X t) y) :
    d.pace ρ t (ρ*X t) y * ((d.field ρ).eval (d.outerPoint ρ t y)).1 = X' t := by
  have hg := h.speed
  rw [pace,w_eq ht,div_mul_eq_mul_div,div_eq_iff hg.ne',← d.outer_eval ht,
    outer_z,Z]
  ring

lemma outer_avoids (ht : t ∈ openI) (h : d.Regular ρ t (ρ*X t) y) :
    d.outerPoint ρ t y ∉ d.mark := by
  rintro ⟨hx,hz⟩
  change X t = 0 at hx
  rw [outer_z,Z,A_eq ht,hx] at hz
  have hq := Q_gt h.disc
  rw [hx] at hq
  exact hq.not_gt (by simpa using hz)

def cruise (d : Plan) (ρ a b u t : ℝ) :=
  d.outerPoint ρ (mix a b t) (d.outside ρ a b u t)
def cruiseTime (d : Plan) (ρ a b u t : ℝ) :=
  (b-a)*d.pace ρ (mix a b t) (ρ*X (mix a b t)) (d.outside ρ a b u t)
def outerImage (d : Plan) (ρ a b u : ℝ) := d.cruise ρ a b u '' T

namespace Crossing

variable {a b u : ℝ}

lemma avoids (h : d.Crossing ρ a b u) (ht : t ∈ T) : d.cruise ρ a b u t ∉ d.mark :=
  outer_avoids (h.span.inside ht) (h.good t ht)

lemma in_region (h : d.Crossing ρ a b u) (ht : t ∈ T) : d.cruise ρ a b u t ∈ d.region :=
  d.outer_mem (h.span.inside ht) _ _

lemma time_pos (h : d.Crossing ρ a b u) (ht : t ∈ T) : 0 < d.cruiseTime ρ a b u t :=
  mul_pos (sub_pos.mpr h.span.lt) (div_pos (mul_pos (w_pos (h.span.inside ht))
    (Q_pos _ _ _)) (h.good _ ht).speed)

lemma time_cont (h : d.Crossing ρ a b u) : ContinuousOn (d.cruiseTime ρ a b u) T := by
  intro t ht
  have hx := (mix_deriv a b t).continuousAt.continuousWithinAt (s := T)
  have hv := ((smooth_X (h.span.inside ht)).continuousAt.tendsto.comp hx.tendsto).const_mul ρ
  have hh := (tendsto_const_nhds (x := ρ)).prodMk_nhds (hx.tendsto.prodMk_nhds
    (hv.prodMk_nhds (h.solution.cont t ht).tendsto))
  have hn := (regular_local (h.good t ht)).2.pace.continuousAt.tendsto.comp hh
  unfold cruiseTime
  simpa only [comp_def,unpack,ContinuousWithinAt] using hn.const_mul (b-a)

lemma second_diff (h : d.Crossing ρ a b u) (ht : t ∈ T) :
    DifferentiableWithinAt ℝ (fun v => (d.cruise ρ a b u v).2) T t := by
  have hm := (mix_deriv a b t).differentiableAt.differentiableWithinAt (s := T)
  have hx := (X_deriv (h.span.inside ht)).differentiableAt.comp_differentiableWithinAt t hm
  have hy := (h.solution.ode _ ht).differentiableWithinAt
  have ha := (smooth_A.differentiable (by norm_num) _).comp_differentiableWithinAt t hm
  have hr : DifferentiableWithinAt ℝ
      (fun v => rad ρ (ρ*X (mix a b v)) (d.outside ρ a b u v)) T t := by
    unfold rad K
    exact differentiableWithinAt_const _ |>.sub
      ((differentiableWithinAt_const _ |>.mul ((differentiableWithinAt_const _).add
      ((differentiableWithinAt_const _ |>.mul hx).pow 2))).mul hy)
  have hq := (differentiableWithinAt_const (1:ℝ)).add (hr.sqrt (h.good t ht).disc.ne')
  have hz := ha.mul hq
  exact ((differentiableWithinAt_const _).div hz (Z_pos (h.span.inside ht) _ _ _).ne').sub_const _

end Crossing

namespace Crossing
variable {a b u : ℝ}

lemma point_ode (h : d.Crossing ρ a b u) (ht : t ∈ T) :
    HasDerivWithinAt (d.cruise ρ a b u)
      (d.cruiseTime ρ a b u t • (d.field ρ).eval (d.cruise ρ a b u t)) T t := by
  have hm := h.span.inside ht
  have hp := h.span.pos
  have hg := h.good t ht
  let vY := fun t => (d.cruise ρ a b u t).2
  let vX := X ∘ mix a b
  let vy := derivWithin vY T t
  let vx := X' (mix a b t)*(b-a)
  have hy : HasDerivWithinAt vY vy T t := (h.second_diff ht).hasDerivWithinAt
  have hx : HasDerivWithinAt vX vx T t :=
    ((X_deriv hm).comp t (mix_deriv a b t)).hasDerivWithinAt
  have hw : HasDerivWithinAt (d.outside ρ a b u)
      (d.Wdot ρ (d.cruise ρ a b u t) (vx,vy)) T t := by
    have he : ∀ v ∈ T, d.outside ρ a b u v = d.W ρ (vX v,vY v) :=
      fun v hv => (d.outer_W (h.span.inside hv) hp (h.good v hv).disc).symm
    exact (Wdot_deriv hx hy (h.in_region ht) ρ).congr he (he t ht)
  have hd := UniqueDiffWithinAt.eq_deriv T (uniqueDiffOn_Icc zero_lt_one t ht) hw
    (h.solution.ode t ht)
  have hz : d.z (d.cruise ρ a b u t) ≠ 0 := by
    rw [cruise,outer_z]
    exact (Z_pos hm _ _ _).ne'
  have hj : 1-2*d.psi (d.cruise ρ a b u t).1 (d.cruise ρ a b u t).2 *
      d.z (d.cruise ρ a b u t) ≠ 0 := d.outer_jacobian hm hg.disc
  apply (hx.prodMk hy).congr_deriv
  apply Wdot_unique hp hz hj
  · simp only [Prod.smul_fst,smul_eq_mul,cruiseTime,cruise,mul_assoc,pace_F hm hg,vx]
    exact mul_comm _ _
  · rw [hd,d.Wdot_smul,cruise,Wdot_outer hm hp hg.disc,cruiseTime,transport,drive,mul_assoc]

lemma to_flight (h : d.Crossing ρ a b u) :
    d.flight ρ (d.outerPoint ρ a u) (d.outerPoint ρ b (d.outside ρ a b u 1))
      (d.outerImage ρ a b u) (d.outsideIntegral ρ a b u) := by
  have hγ := ride_of_param (γ := d.cruise ρ a b u) (F := d.field ρ)
    (d.corrected_cont ρ) h.time_cont (fun _ ht => h.time_pos ht)
    (fun _ ht => h.in_region ht) (fun _ ht => h.point_ode ht)
    (fun _ ht => h.avoids (Ioo_subset_Icc_self ht))
  have he : (∫ t in (0:ℝ)..1, d.cruiseTime ρ a b u t*d.corrected ρ (d.cruise ρ a b u t)) =
      d.outsideIntegral ρ a b u := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    change d.cruiseTime ρ a b u t*d.corrected ρ (d.cruise ρ a b u t) = d.outsideDensity ρ a b u t
    rw [cruiseTime,cruise,d.outer_corrected (h.span.inside ht),mul_assoc]
    rfl
  have hl : d.cruise ρ a b u 0 = d.outerPoint ρ a u := by rw [cruise,mix_left,h.solution.init]
  have hr : d.cruise ρ a b u 1 = d.outerPoint ρ b (d.outside ρ a b u 1) := by rw [cruise,mix_right]
  rw [he,hl,hr] at hγ
  exact hγ

end Crossing


end I41.Lower.Plan
