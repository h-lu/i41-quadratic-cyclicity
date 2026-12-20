module

public import I41.Lower.InnerChart

@[expose] public section

/-! The removable singularity of the central vector field, including the
one-sided limits needed for the corrected divergence. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Lower

def weight (ρ y : ℝ) := ρ / (height ρ y + ρ)

lemma weight_range {ρ : ℝ} (hρ : 0 < ρ) (y : ℝ) : weight ρ y ∈ Icc 0 1 := by
  have hp := (height_spec hρ y).1
  exact ⟨(div_pos hρ (add_pos hp hρ)).le,
    (div_le_one (add_pos hp hρ)).mpr (le_add_of_nonneg_left hp.le)⟩

variable {α : Type*} {l : Filter α} {r X Y Z : α → ℝ} {x y z : ℝ}

lemma unit_mul_zero (hX : ∀ᶠ i in l, X i ∈ Icc 0 1) (hY : Tendsto Y l (𝓝 0)) :
    Tendsto (fun i => X i * Y i) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hX,Metric.tendsto_nhds.mp hY ε hε] with i hi hj
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg hi.1]
  rw [Real.dist_eq,sub_zero] at hj
  exact (mul_le_of_le_one_left (abs_nonneg _) hi.2).trans_lt hj

lemma weight_pos_limit (hr : Tendsto r l (𝓝[>] 0)) (hY : Tendsto Y l (𝓝 y)) (hy : 0 < y) :
    Tendsto (fun i => weight (r i) (Y i)) l (𝓝 0) := by
  have hr₀ := (tendsto_nhdsWithin_iff.mp hr).1
  have hn := (height_zero hr hY).add hr₀
  rw [max_eq_left hy.le,add_zero] at hn
  simpa [weight] using! hr₀.div hn hy.ne'

lemma weight_neg_limit (hr : Tendsto r l (𝓝[>] 0)) (hY : Tendsto Y l (𝓝 y)) (hy : y < 0) :
    Tendsto (fun i => weight (r i) (Y i)) l (𝓝 1) := by
  have ht := height_zero hr hY
  rw [max_eq_right hy.le] at ht
  have hp : ∀ᶠ i in l, 0 < r i := (tendsto_nhdsWithin_iff.mp hr).2
  have hw := hp.mono (fun i hi => weight_range hi (Y i))
  have hv := hw.mono (fun i hi => show 1-weight (r i) (Y i) ∈ Icc 0 1 from
    ⟨sub_nonneg.mpr hi.2,sub_le_self _ hi.1⟩)
  have h₁ := unit_mul_zero hv ht
  have hl := (Real.continuous_mul_log.tendsto 0).comp ht
  simp only [zero_mul,comp_def] at hl
  have h₂ := unit_mul_zero hw hl
  have h₃ := ((h₁.add h₂).div hY hy.ne).const_sub 1
  rw [zero_add,zero_div,sub_zero] at h₃
  apply h₃.congr'
  filter_upwards [hp,hY.eventually_lt_const hy] with i hi hj
  obtain ⟨ha,he⟩ := height_spec hi (Y i)
  unfold liftHeight at he
  simp only [weight,Pi.div_apply]
  have hn := hj.ne
  field_simp
  linear_combination -height (r i) (Y i) * he

namespace Plan
variable (d : Plan) {k : ℝ}

def den (k ρ x y : ℝ) :=
  d.D ρ x (d.eta k ρ x y) / (height ρ y + ρ)

lemma den_eq {ρ : ℝ} (hρ : 0 < ρ) (k x y : ℝ) :
    d.den k ρ x y = d.L ρ x (d.eta k ρ x y) * d.guard k x +
      weight ρ y * (d.driftP ρ x - d.L ρ x (d.eta k ρ x y) * d.guard k x) := by
  have hp := (height_spec hρ y).1
  unfold den D weight eta
  field_simp
  ring

lemma den_pos_iff {ρ : ℝ} (hρ : 0 < ρ) (k x y : ℝ) :
    0 < d.den k ρ x y ↔ 0 < d.D ρ x (d.eta k ρ x y) :=
  div_pos_iff_of_pos_right (add_pos (height_spec hρ y).1 hρ)

lemma eta_limit (k : ℝ) (hr : Tendsto r l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 x))
    (hy : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => d.eta k (r i) (X i) (Y i)) l (𝓝 (d.guard k x * max y 0)) :=
  (((d.guard_smooth k).continuous.tendsto x).comp hx).mul (height_zero hr hy)

lemma limit_L (hr : Tendsto r l (𝓝 0)) (hx : Tendsto X l (𝓝 x)) (hz : Tendsto Z l (𝓝 z)) :
    Tendsto (fun i => d.L (r i) (X i) (Z i)) l (𝓝 1) := by
  have hc : Continuous (fun q : ℝ × Plane => d.L q.1 q.2.1 q.2.2) := by
    unfold L U j
    fun_prop
  simpa [comp_def,L,U] using (hc.tendsto (0,x,z)).comp (hr.prodMk_nhds (hx.prodMk_nhds hz))

lemma limit_R (hr : Tendsto r l (𝓝 0)) (hx : Tendsto X l (𝓝 x)) (hz : Tendsto Z l (𝓝 z)) :
    Tendsto (fun i => d.R (r i) (X i) (Z i)) l (𝓝 x) := by
  have hc : Continuous (fun q : ℝ × Plane => d.R q.1 q.2.1 q.2.2) := by
    unfold R J j
    fun_prop
  simpa [comp_def,R] using (hc.tendsto (0,x,z)).comp (hr.prodMk_nhds (hx.prodMk_nhds hz))

lemma limit_E (hr : Tendsto r l (𝓝 0)) (hx : Tendsto X l (𝓝 x)) (hz : Tendsto Z l (𝓝 z)) :
    Tendsto (fun i => d.E (r i) (X i) (Z i)) l (𝓝 (d.P' x-z)) := by
  have hc : Continuous (fun q : ℝ × Plane => d.E q.1 q.2.1 q.2.2) := by
    unfold E U J j
    fun_prop
  simpa [comp_def,E_zero] using (hc.tendsto (0,x,z)).comp (hr.prodMk_nhds (hx.prodMk_nhds hz))

lemma limit_den (hr : Tendsto r l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 x))
    (hy : Tendsto Y l (𝓝 y)) (h : k ≤ d.P x ∨ 0 < y) :
    Tendsto (fun i => d.den k (r i) (X i) (Y i)) l (𝓝 (d.guard k x)) := by
  obtain ⟨hr₀,hp⟩ := tendsto_nhdsWithin_iff.mp hr
  have hL := (d.limit_L hr₀ hx (d.eta_limit k hr hx hy)).mul
    (((d.guard_smooth k).continuous.tendsto x).comp hx)
  simp only [one_mul,comp_def] at hL
  have hP : Tendsto (fun i => d.driftP (r i) (X i)) l (𝓝 (d.P x)) := by
    have ht := ((d.P_deriv x).continuousAt.tendsto.comp hx).add
      (((hr₀.pow 2).mul_const d.d₂).mul (hx.pow 3))
    simpa [driftP] using ht
  have hm : Tendsto (fun i => weight (r i) (Y i) * (d.driftP (r i) (X i) -
      d.L (r i) (X i) (d.eta k (r i) (X i) (Y i)) * d.guard k (X i))) l (𝓝 0) := by
    rcases h with h|h
    · apply unit_mul_zero (hp.mono fun i hi => weight_range hi _)
      simpa only [guard_eq h,sub_self] using hP.sub hL
    · simpa only [zero_mul] using (weight_pos_limit hr hy h).mul (hP.sub hL)
  have ht := hL.add hm
  rw [add_zero] at ht
  exact ht.congr' (hp.mono fun i hi => (d.den_eq hi k _ _).symm)

lemma limit_innerRhs (hk : 0 < k) (hr : Tendsto r l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 x))
    (hy : Tendsto Y l (𝓝 y)) (h : k ≤ d.P x ∨ 0 < y) :
    Tendsto (fun i => d.innerRhs k (r i) (X i) (Y i)) l (𝓝 (d.innerLimit k x y)) := by
  obtain ⟨hr₀,hp⟩ := tendsto_nhdsWithin_iff.mp hr
  have hn := (d.guard_pos hk x).ne'
  have h₁ := (d.limit_R hr₀ hx (d.eta_limit k hr hx hy)).div (d.limit_den hr hx hy h) hn
  have h₂ := (((d.guard'_smooth k).continuous.tendsto x).comp hx).div
    (((d.guard_smooth k).continuous.tendsto x).comp hx) hn
  have ht := h₁.sub (((height_zero hr hy).add hr₀).mul h₂)
  rw [show x / d.guard k x - (max y 0 + 0) * (d.guard' k x / d.guard k x) =
    d.innerLimit k x y by unfold innerLimit; ring] at ht
  apply ht.congr'
  filter_upwards with i
  simp only [Pi.div_apply,comp_def,innerRhs,den,div_div_eq_mul_div,mul_sub]
  ring

end Plan

namespace Plan
variable (d : Plan) {k : ℝ}

def costFactor (k ρ x y : ℝ) :=
  d.E ρ x (d.eta k ρ x y) / d.den k ρ x y

lemma innerCost_eq {ρ : ℝ} (hρ : 0 < ρ) (k x y : ℝ) :
    d.innerCost ρ x (d.eta k ρ x y) = weight ρ y * d.costFactor k ρ x y := by
  have h := (add_pos (height_spec hρ y).1 hρ).ne'
  unfold innerCost weight costFactor den
  rw [div_div_eq_mul_div]
  field_simp

lemma limit_costFactor (hk : 0 < k) (hr : Tendsto r l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 x))
    (hy : Tendsto Y l (𝓝 y)) (h : k ≤ d.P x ∨ 0 < y) :
    Tendsto (fun i => d.costFactor k (r i) (X i) (Y i)) l
      (𝓝 ((d.P' x-d.guard k x * max y 0)/d.guard k x)) :=
  (d.limit_E (tendsto_nhdsWithin_iff.mp hr).1 hx (d.eta_limit k hr hx hy)).div
    (d.limit_den hr hx hy h) (d.guard_pos hk x).ne'

lemma limit_innerCost_neg (hk : 0 < k) (hr : Tendsto r l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 x))
    (hy : Tendsto Y l (𝓝 y)) (h : k ≤ d.P x) (hn : y < 0) :
    Tendsto (fun i => d.innerCost (r i) (X i) (d.eta k (r i) (X i) (Y i)))
      l (𝓝 (d.P' x / d.P x)) := by
  have ht := (weight_neg_limit hr hy hn).mul (d.limit_costFactor hk hr hx hy (.inl h))
  rw [max_eq_right hn.le,mul_zero,sub_zero,one_mul,guard_eq h] at ht
  exact ht.congr' ((tendsto_nhdsWithin_iff.mp hr).2.mono fun i hi =>
    (d.innerCost_eq hi k _ _).symm)

lemma limit_innerCost_pos (hk : 0 < k) (hr : Tendsto r l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 x))
    (hy : Tendsto Y l (𝓝 y)) (hn : 0 < y) :
    Tendsto (fun i => d.innerCost (r i) (X i) (d.eta k (r i) (X i) (Y i)))
      l (𝓝 0) := by
  have ht := (weight_pos_limit hr hy hn).mul (d.limit_costFactor hk hr hx hy (.inr hn))
  rw [zero_mul] at ht
  exact ht.congr' ((tendsto_nhdsWithin_iff.mp hr).2.mono fun i hi =>
    (d.innerCost_eq hi k _ _).symm)

lemma smooth_R (ρ : ℝ) : ContDiff ℝ 1 (uncurry (d.R ρ)) := by
  unfold uncurry R J j; fun_prop

lemma smooth_D (ρ : ℝ) : ContDiff ℝ 1 (uncurry (d.D ρ)) := by
  unfold uncurry D driftP L U P cubic; fun_prop

lemma smooth_E (ρ : ℝ) : ContDiff ℝ 1 (uncurry (d.E ρ)) := by
  unfold uncurry E U J; fun_prop

lemma smooth_eta (k : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : ContDiff ℝ 1 (uncurry (d.eta k ρ)) :=
  ((d.guard_smooth k).comp contDiff_fst).mul ((height_smooth hρ).comp contDiff_snd)

lemma nice_innerRhs (hk : 0 < k) {ρ : ℝ} (hρ : 0 < ρ)
    (h : 0 < d.D ρ x (d.eta k ρ x y)) : Nice (d.innerRhs k ρ) (x,y) := by
  have hη := contDiff_fst.prodMk (d.smooth_eta k hρ)
  have hR := ((d.smooth_R ρ).comp hη).contDiffAt (x := (x,y))
  have hD := ((d.smooth_D ρ).comp hη).contDiffAt (x := (x,y))
  have hC := ((d.guard_smooth k).comp (contDiff_fst (E := ℝ) (F := ℝ))).contDiffAt (x := (x,y))
  have hC' := ((d.guard'_smooth k).comp (contDiff_fst (E := ℝ) (F := ℝ))).contDiffAt (x := (x,y))
  have hH := ((height_smooth hρ).comp (contDiff_snd (E := ℝ) (F := ℝ))).contDiffAt (x := (x,y))
  exact (hH.add (contDiffAt_const (c := ρ))).mul
    ((hR.div hD h.ne').sub (hC'.div hC (d.guard_pos hk x).ne'))

end Plan


end I41.Lower
