module

public import I41.Count.Closure

@[expose] public section

/-! Rational normalization in the original height. The quotient dictating
the variation has a simple pole plus an explicitly controlled smooth part.
Derivatives of the two polynomials are in the v coordinate. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
open Circuit Lower

def P (θ : Params) (v : ℝ) := R θ v*ell θ v-S θ v*M θ v
def Q (θ : Params) (v : ℝ) := (3*v^2-θ 3)*ell θ v-M θ v*(-θ 0+3*θ 1*v)
def A (θ : Params) (v : ℝ) := M θ v / ell θ v
def k (θ : Params) (v : ℝ) := S θ v / ell θ v
def N (θ : Params) (v : ℝ) := P θ v / ell θ v^2

def p₁ (θ : Params) := 1-θ 0*θ 4+θ 1*θ 2
def p₂ (θ : Params) := 1-θ 0+θ 1*θ 4+θ 1*θ 3
def p₃ (θ : Params) := θ 1-θ 0

def q₀ (θ : Params) := -θ 3-θ 0*θ 2
def q₁ (θ : Params) := 3*θ 1*θ 2
def q₂ (θ : Params) := 3+2*θ 1*θ 3
def q₃ (θ : Params) := -2*θ 0

lemma P_eq (θ : Params) (v : ℝ) : P θ v =
    θ 4+p₁ θ*v+p₂ θ*v^2+p₃ θ*v^3 := by
  unfold P p₁ p₂ p₃ R ell S M; ring

lemma Q_eq (θ : Params) (v : ℝ) : Q θ v =
    q₀ θ+q₁ θ*v+q₂ θ*v^2+q₃ θ*v^3 := by
  unfold Q q₀ q₁ q₂ q₃ ell M; ring

def P₁ (θ : Params) (u : ℝ) := p₁ θ+2*p₂ θ*u+3*p₃ θ*u^2
def P₂ (θ : Params) (u : ℝ) := p₂ θ+3*p₃ θ*u
def Q₁ (θ : Params) (u : ℝ) := q₁ θ+2*q₂ θ*u+3*q₃ θ*u^2
def Q₂ (θ : Params) (u : ℝ) := q₂ θ+3*q₃ θ*u

def secant (θ : Params) (u v : ℝ) :=
  P₁ θ u+P₂ θ u*(v-u)+p₃ θ*(v-u)^2

lemma P_increment (θ : Params) (u v : ℝ) : P θ v = P θ u+(v-u)*secant θ u v := by
  rw [P_eq,P_eq]
  unfold secant P₁ P₂; ring

lemma Q_increment (θ : Params) (u v : ℝ) : Q θ v =
    Q θ u+Q₁ θ u*(v-u)+Q₂ θ u*(v-u)^2+q₃ θ*(v-u)^3 := by
  rw [Q_eq,Q_eq]
  unfold Q₁ Q₂; ring

def pole (θ : Params) (u : ℝ) := -Q θ u/P₁ θ u
def common (θ : Params) (u : ℝ) := (Q₁ θ u+pole θ u*P₂ θ u)/P₁ θ u
def numerator (θ : Params) (u v : ℝ) :=
  Q₂ θ u+pole θ u*p₃ θ-common θ u*P₂ θ u+(q₃ θ-common θ u*p₃ θ)*(v-u)
def coeff (θ : Params) (u v : ℝ) := numerator θ u v/secant θ u v

lemma Q_split {θ : Params} {u v : ℝ} (hu : P₁ θ u ≠ 0) (hv : secant θ u v ≠ 0) :
    Q θ v = secant θ u v * (-pole θ u + (v-u)*(common θ u + (v-u)*coeff θ u v)) := by
  have he : P₁ θ u*pole θ u = -Q θ u := mul_div_cancel₀ _ hu
  have he' : P₁ θ u*common θ u = Q₁ θ u+pole θ u*P₂ θ u := mul_div_cancel₀ _ hu
  have he'' : secant θ u v*coeff θ u v = numerator θ u v := mul_div_cancel₀ _ hv
  rw [Q_increment θ u v]
  unfold secant numerator at *
  linear_combination he - (v-u)*he' - (v-u)^2*he''

lemma A_deriv {θ : Params} {v : ℝ} (he : ell θ v ≠ 0) :
    HasDerivAt (A θ) (k θ v*A θ v+Q θ v/ell θ v^2) v := by
  have h := hasDerivAt_id' v
  have hm : HasDerivAt (M θ) (3*v^2-θ 3) v := by
    exact (((h.pow 3).sub (h.const_mul (θ 3))).sub_const (θ 2)).congr_deriv (by norm_num)
  have hl : HasDerivAt (ell θ) (-θ 0+2*θ 1*v) v := by
    exact (((h.const_mul (θ 0)).const_sub 1).add ((h.pow 2).const_mul (θ 1))).congr_deriv (by ring)
  apply (hm.div hl he).congr_deriv
  unfold k A Q S; field_simp; ring

lemma normalized {θ : Params} {v z : ℝ} (he : ell θ v ≠ 0) (hd : D θ v z ≠ 0) :
    z * G θ v z / D θ v z = k θ v*z + N θ v*z/(z+A θ v) := by
  have hs : z + A θ v = D θ v z / ell θ v := by
    unfold A D; field_simp; ring
  rw [hs]
  unfold k N P G
  field_simp
  unfold D
  ring

def pivot (θ : Params) : ℝ :=
  open Classical in
  if h : ∃ u ∈ Icc (-1:ℝ) 1, P θ u = 0 then h.choose else 0

lemma P_center (v : ℝ) : P Circuit.center v = v := by
  simp [P_eq,Circuit.center,p₁,p₂,p₃]

lemma secant_center (u v : ℝ) : secant Circuit.center u v = 1 := by
  simp [secant,P₁,P₂,Circuit.center,p₁,p₂,p₃]

lemma P_cont : Continuous (fun q : Params × ℝ => P q.1 q.2) := by
  unfold P R S M ell; fun_prop

lemma pivot_eq : ∀ᶠ θ in 𝓝 Circuit.center, pivot θ ∈ Icc (-1:ℝ) 1 ∧ P θ (pivot θ) = 0 := by
  have hc (v : ℝ) : Tendsto (fun θ => P θ v) (𝓝 Circuit.center) (𝓝 v) := by
    have h := (show Continuous (fun θ => P θ v) by unfold P R S M ell; fun_prop).tendsto
      Circuit.center
    simpa [P_center] using h
  filter_upwards [(hc (-1)).eventually_lt_const (by norm_num : (-1:ℝ) < 0),
    (hc 1).eventually_const_lt zero_lt_one] with θ hl hr
  have hp : Continuous (P θ) := by unfold P R S M ell; fun_prop
  have hs : ∃ u ∈ Icc (-1:ℝ) 1, P θ u = 0 :=
    intermediate_value_Icc (by norm_num) hp.continuousOn (show 0 ∈ Icc _ _ from ⟨hl.le,hr.le⟩)
  unfold pivot
  rw [dite_eq_left hs]
  exact hs.choose_spec

lemma pivot_center : pivot Circuit.center = 0 := by
  simpa [P_center] using (pivot_eq.self_of_nhds).2

lemma pivot_lim : Tendsto pivot (𝓝 Circuit.center) (𝓝 0) := by
  have hs : ∀ᶠ θ in 𝓝 Circuit.center, ∀ v ∈ Icc (-1:ℝ) 1, 1/2 < secant θ 0 v := by
    refine compact_uniform isCompact_Icc fun v _ => ?_
    have hc : Continuous (fun p : Params × ℝ => secant p.1 0 p.2) := by
      unfold secant P₁ P₂ p₁ p₂ p₃; fun_prop
    have hl : 𝓝 Circuit.center ×ˢ 𝓝[Icc (-1:ℝ) 1] v ≤ 𝓝 (Circuit.center,v) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mono le_rfl nhdsWithin_le_nhds
    exact (hc.continuousAt.tendsto.mono_left hl).eventually_const_lt
      (by simp [secant_center]; norm_num)
  have ht : Tendsto (fun θ => P θ 0) (𝓝 Circuit.center) (𝓝 0) := by
    simpa [P_center] using (show Continuous (fun θ => P θ 0) by
      unfold P R S M ell; fun_prop).tendsto Circuit.center
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [pivot_eq,hs,(Metric.tendsto_nhds.mp ht) (ε/2) (half_pos hε)] with θ h h₁ h₂
  have he := P_increment θ 0 (pivot θ)
  rw [h.2,sub_zero] at he
  have h₃ := h₁ _ h.1
  rw [Real.dist_eq,sub_zero,abs_lt] at h₂ ⊢
  constructor
  · by_contra! hn
    nlinarith
  · by_contra! hn
    nlinarith



def a (θ : Params) := A θ (pivot θ)
def d (θ : Params) := pole θ (pivot θ)
def lin (θ : Params) := common θ (pivot θ)

lemma small_coeff :
    Tendsto a (𝓝 Circuit.center) (𝓝 0) ∧ Tendsto d (𝓝 Circuit.center) (𝓝 0) ∧
    Tendsto lin (𝓝 Circuit.center) (𝓝 0) := by
  have hn := tendsto_id.prodMk_nhds pivot_lim
  have hs : P₁ Circuit.center 0 ≠ 0 := by simp [P₁,p₁,Circuit.center]
  have he : ell Circuit.center 0 ≠ 0 := by simp [ell]
  have hc : ContinuousAt (fun q : Params × ℝ => A q.1 q.2) (Circuit.center,0) := by
    unfold A M ell
    fun_prop (disch := exact he)
  have hd : ContinuousAt (fun q : Params × ℝ => pole q.1 q.2) (Circuit.center,0) := by
    unfold pole Q M ell P₁ p₁ p₂ p₃
    fun_prop (disch := exact hs)
  have hl : ContinuousAt (fun q : Params × ℝ => common q.1 q.2) (Circuit.center,0) := by
    unfold common Q₁ q₁ q₂ q₃ P₁ P₂ p₁ p₂ p₃
    fun_prop (disch := exact hs)
  have hA : A Circuit.center 0 = 0 := by simp [A,M,Circuit.center]
  have hD : pole Circuit.center 0 = 0 := by simp [pole,Q,M,Circuit.center]
  have hL : common Circuit.center 0 = 0 := by rw [common,hD]; simp [Q₁,q₁,Circuit.center]
  refine ⟨?_,?_,?_⟩
  · unfold a
    simpa only [comp_def,id_eq,hA] using hc.tendsto.comp hn
  · unfold d
    simpa only [comp_def,id_eq,hD] using hd.tendsto.comp hn
  · unfold lin
    simpa only [comp_def,id_eq,hL] using hl.tendsto.comp hn

def secV (θ : Params) (u v : ℝ) := P₂ θ u+2*p₃ θ*(v-u)
def coeffV (θ : Params) (u v : ℝ) :=
  (q₃ θ-common θ u*p₃ θ-coeff θ u v*secV θ u v)/secant θ u v
def coeffVV (θ : Params) (u v : ℝ) :=
  (-2*coeffV θ u v*secV θ u v-2*p₃ θ*coeff θ u v)/secant θ u v
def wt (θ : Params) (u v : ℝ) := secant θ u v/ell θ v^2
def wtV (θ : Params) (u v : ℝ) :=
  (secV θ u v*ell θ v-2*secant θ u v*(-θ 0+2*θ 1*v))/ell θ v^3

lemma secant_deriv (θ : Params) (u v : ℝ) :
    HasDerivAt (secant θ u) (secV θ u v) v := by
  have h := (hasDerivAt_id' v).sub_const u
  apply (((h.const_mul (P₂ θ u)).const_add (P₁ θ u)).add
    ((h.pow 2).const_mul (p₃ θ))).congr_deriv
  unfold secV; ring

lemma coeff_deriv {θ : Params} {u v : ℝ} (hn : secant θ u v ≠ 0) :
    HasDerivAt (coeff θ u) (coeffV θ u v) v := by
  have hd : HasDerivAt (numerator θ u) (q₃ θ-common θ u*p₃ θ) v := by
    apply ((((hasDerivAt_id' v).sub_const u).const_mul
      (q₃ θ-common θ u*p₃ θ)).const_add (Q₂ θ u+pole θ u*p₃ θ-common θ u*P₂ θ u)).congr_deriv
    ring
  apply (hd.div (secant_deriv θ u v) hn).congr_deriv
  unfold coeffV coeff
  field_simp

lemma coeffV_deriv {θ : Params} {u v : ℝ} (hn : secant θ u v ≠ 0) :
    HasDerivAt (coeffV θ u) (coeffVV θ u v) v := by
  have hs : HasDerivAt (secV θ u) (2*p₃ θ) v := by
    apply ((((hasDerivAt_id' v).sub_const u).const_mul
      (2*p₃ θ)).const_add (P₂ θ u)).congr_deriv
    ring
  apply ((((coeff_deriv hn).mul hs).const_sub
    (q₃ θ-common θ u*p₃ θ)).div (secant_deriv θ u v) hn).congr_deriv
  simp only [Pi.mul_apply,coeffVV,coeffV]
  field_simp
  ring

lemma wt_deriv {θ : Params} (u : ℝ) {v : ℝ} (he : ell θ v ≠ 0) :
    HasDerivAt (wt θ u) (wtV θ u v) v := by
  have h := hasDerivAt_id' v
  have hl : HasDerivAt (ell θ) (-θ 0+2*θ 1*v) v := by
    exact (((h.const_mul (θ 0)).const_sub 1).add ((h.pow 2).const_mul (θ 1))).congr_deriv (by ring)
  apply ((secant_deriv θ u v).div (hl.pow 2) (pow_ne_zero _ he)).congr_deriv
  simp only [Pi.pow_apply,wtV]
  field_simp
  ring


end I41.Count
