module

public import I41.Problem
public import I41.Lower.Three

@[expose] public section

/-!
An explicit quadratic family for the realization argument. The six coefficients
in each component are in the same basis as the original problem. The free
quartic coefficient specifies the inhomogeneous term of the outer equation.
-/
noncomputable section
open Set Real Filter Topology

namespace I41.Lower

def canonical (c : ℝ) : QuadField :=
  ⟨0,1,-1,1,0,0,0,c,0,1,1,0⟩

lemma canonical_eval (c x y : ℝ) :
    (canonical c).eval (x,y) = (x-y+x^2, c*x+x^2+x*y) := by
  simp [canonical, QuadField.eval, sub_eq_add_neg]

lemma continuous_canonical : Continuous canonical := by
  change Continuous (fun c : ℝ => QuadField.toFinCLE.symm ![0,1,-1,1,0,0,0,c,0,1,1,0])
  refine QuadField.toFinCLE.symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

structure Plan where
  c : ℝ
  e : ℝ
  p : ℝ

namespace Plan

def g (d : Plan) := 1-5/2*d.e
def a (d : Plan) := 5/2*d.e-3/2*d.e^2
def b (d : Plan) := -3/2*d.e^2
def q₃ (d : Plan) := 8*d.p+d.a
def q₂ (d : Plan) := 2*d.c*d.p+3*d.q₃
def d₁ (d : Plan) := d.c*d.q₂
def d₂ (d : Plan) := 3/2*d.c*d.q₃ + 2*d.q₂ - d.a*d.c/2
def B (d : Plan) := (d.c+1)/2
def f (d : Plan) (x : ℝ) := x^2+2*x+d.c
def A (d : Plan) (x : ℝ) := d.p*x^4+d.q₃*x^3+d.q₂*x^2
def A' (d : Plan) (x : ℝ) := 4*d.p*x^3+3*d.q₃*x^2+2*d.q₂*x
def P (d : Plan) (x : ℝ) := cubic d.e x
def P' (d : Plan) (x : ℝ) := 3*x^2+2*d.g*x-d.a
def psi (d : Plan) (x y : ℝ) := y-(x^2-d.c)/2
def forcing (d : Plan) (ρ x y : ℝ) := d.d₁*x+d.d₂*x^2-d.a*x^2*y-d.b*ρ*x*y^2

def field (d : Plan) (ρ : ℝ) : QuadField :=
  ⟨0,1,-1,1+d.g*ρ,d.a*ρ^2,d.b*ρ^3,
   0,(1+d.g*ρ)*d.c+ρ^2*d.d₁,0,1+ρ^2*d.d₂,1+2*d.g*ρ,0⟩

variable (d : Plan)

lemma field_zero : d.field 0 = canonical d.c := by simp [field,canonical]

lemma continuous_field : Continuous d.field := by
  change Continuous (fun ρ : ℝ => QuadField.toFinCLE.symm
    ![0,1,-1,1+d.g*ρ,d.a*ρ^2,d.b*ρ^3,0,(1+d.g*ρ)*d.c+ρ^2*d.d₁,0,
      1+ρ^2*d.d₂,1+2*d.g*ρ,0])
  refine QuadField.toFinCLE.symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

lemma field_eval (ρ x y : ℝ) : (d.field ρ).eval (x,y) =
    (x-y+(1+d.g*ρ)*x^2+d.a*ρ^2*x*y+d.b*ρ^3*y^2,
      (1+d.g*ρ)*d.c*x+x^2+(1+2*d.g*ρ)*x*y+ρ^2*(d.d₁*x+d.d₂*x^2)) := by
  apply Prod.ext <;> dsimp [field,QuadField.eval] <;> ring

lemma drift (ρ x y : ℝ) :
    ((d.field ρ).eval (x,y)).2 - x*((d.field ρ).eval (x,y)).1 =
      2*(1+d.g*ρ)*x*d.psi x y + ρ^2 * d.forcing ρ x y := by
  rw [field_eval]
  dsimp [psi,forcing]
  ring

lemma divergence (ρ x y : ℝ) :
    (d.field ρ).div (x,y) = 1+(3+4*d.g*ρ)*x+d.a*ρ^2*y := by
  dsimp [field,QuadField.div]
  ring

lemma P_eq (x : ℝ) : d.P x = x^3+d.g*x^2-d.a*x-d.b := by
  unfold P cubic g a b
  ring

lemma P_deriv (x : ℝ) : HasDerivAt d.P (d.P' x) x := by
  rw [show d.P = fun t => t^3+d.g*t^2-d.a*t-d.b from funext d.P_eq]
  have h := hasDerivAt_id' x
  apply ((((h.pow 3).add ((h.pow 2).const_mul d.g)).sub (h.const_mul d.a)).sub_const d.b).congr_deriv
  unfold P'
  ring

lemma f_pos (hc : 1 < d.c) (x : ℝ) : 0 < d.f x := by
  unfold f
  nlinarith [sq_nonneg (x+1)]

lemma A_deriv (x : ℝ) : HasDerivAt d.A (d.A' x) x := by
  have h := hasDerivAt_id' x
  apply ((((h.pow 4).const_mul d.p).add ((h.pow 3).const_mul d.q₃)).add
    ((h.pow 2).const_mul d.q₂)).congr_deriv
  unfold A'
  ring

lemma particular (x : ℝ) :
    d.f x / 2 * d.A' x - 2*x*d.A x = d.forcing 0 x ((x^2-d.c)/2) := by
  unfold f A' A forcing d₁ d₂ q₂ q₃
  ring

end Plan

def scale (h : ℝ) := -4*π / log (multiplier h)
def tuned (h : ℝ) : Plan := ⟨1+scale h^2,h^2,-offset h/(4*(1-multiplier h))⟩

lemma multiplier_zero : Tendsto multiplier (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have ht : Continuous multiplier := by unfold multiplier; fun_prop
    simpa [multiplier] using (ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with h hh
    change 0 < h at hh
    change 0 < 2*h^5
    positivity

lemma multiplier_small : ∀ᶠ h in 𝓝[>] (0:ℝ), multiplier h ∈ Ioo 0 1 :=
  multiplier_zero.eventually (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1))

lemma scale_pos {h : ℝ} (hm : multiplier h ∈ Ioo 0 1) : 0 < scale h :=
  div_pos_of_neg_of_neg (by exact mul_neg_of_neg_of_pos (by norm_num) pi_pos)
    (log_neg hm.1 hm.2)

lemma tuned_c_gt {h : ℝ} (hm : multiplier h ∈ Ioo 0 1) : 1 < (tuned h).c :=
  lt_add_of_pos_right _ (sq_pos_of_pos (scale_pos hm))

lemma tuned_c_lim : Tendsto (fun h => (tuned h).c) (𝓝[>] 0) (𝓝 1) := by
  have ht : Tendsto scale (𝓝[>] 0) (𝓝 0) :=
    (tendsto_log_nhdsGT_zero.comp multiplier_zero).const_div_atBot _
  simpa [tuned] using (ht.pow 2).const_add 1

lemma tuned_log {h : ℝ} (hm : multiplier h ∈ Ioo 0 1) :
    -4*π / √((tuned h).c-1) = log (multiplier h) := by
  simp only [tuned,add_sub_cancel_left,sqrt_sq (scale_pos hm).le]
  unfold scale
  have hn := (log_neg hm.1 hm.2).ne
  have hp := pi_pos
  field_simp

lemma tuned_offset {h : ℝ} (hm : multiplier h ∈ Ioo 0 1) :
    4*(tuned h).p*(1-multiplier h) = -offset h := by
  have hn := (sub_pos.mpr hm.2).ne'
  dsimp [tuned]
  field_simp

lemma family_near {U : Set QuadField} (hU : U ∈ 𝓝 (canonical 1)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ ρ in 𝓝[>] (0:ℝ), (tuned h).field ρ ∈ U := by
  filter_upwards [(continuous_canonical.continuousAt.tendsto.comp tuned_c_lim).eventually
    (eventually_mem_nhds_iff.mpr hU)] with h hh
  have ht := ((tuned h).continuous_field.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [Plan.field_zero] at ht
  exact ht.eventually hh

end I41.Lower
