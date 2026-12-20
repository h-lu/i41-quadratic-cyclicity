module

public import I41.Lower.OuterRegular

@[expose] public section

/-! The outer ODE on a fixed unit interval, with moving endpoints. -/
noncomputable section
open Set Filter Topology Real Function MeasureTheory
open scoped NNReal
namespace I41.Lower

lemma within_endpoints {f g : ℝ → ℝ} (hf : ContinuousOn f T) (hg : ContinuousOn g T)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt f (g t) t) :
    ∀ t ∈ T, HasDerivWithinAt f (g t) T t := by
  let v := fun t => g (clampIcc 0 1 zero_le_one t)
  have hv : Continuous v := (continuousOn_iff_continuous_domRestrict.mp hg).comp
    (continuous_clampIcc 0 1 zero_le_one)
  have he : EqOn v g T := fun t ht => congrArg g (clampIcc_of_mem zero_le_one ht)
  have hi : EqOn f (fun t => (∫ x in (0:ℝ)..t, v x) + f 0) T := by
    intro t ht
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hf.mono (Icc_subset_Icc le_rfl ht.2))
      (f' := v) (fun x hx => by
        have hmem : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,hx.2.trans_le ht.2⟩
        rw [he (Ioo_subset_Icc_self hmem)]
        exact hd x hmem) (hv.intervalIntegrable 0 t)
    exact (sub_add_cancel _ _).symm.trans (congrArg (· + f 0) h.symm)
  intro t ht
  have h := intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 t)
    hv.stronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt
  rw [he ht] at h
  exact (h.add_const (f 0)).hasDerivWithinAt.congr (fun _ hx => hi hx) (hi ht)

namespace Line
def mix (a b t : ℝ) := a+(b-a)*t

@[simp] lemma mix_left (a b : ℝ) : mix a b 0 = a := by simp [mix]
@[simp] lemma mix_right (a b : ℝ) : mix a b 1 = b := by unfold mix; ring

lemma mix_deriv (a b t : ℝ) : HasDerivAt (mix a b) (b-a) t := by
  apply (((hasDerivAt_id' t).const_mul (b-a)).const_add a).congr_deriv
  ring

lemma mix_range {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ T) : mix a b t ∈ Icc a b := by
  unfold mix
  exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab) ht.1),
    by nlinarith [ht.2]⟩

lemma mix_mem {t : ℝ} (ht : t ∈ T) : mix (-1) 1 t ∈ closedI :=
  mix_range (by norm_num) ht

lemma mix_open {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : mix (-1) 1 t ∈ openI := by
  unfold mix
  constructor <;> linarith [ht.1,ht.2]

lemma mix_limit {α : Type*} {l : Filter α} {a b t : ℝ} {p q u : α → ℝ}
    (hp : Tendsto p l (𝓝 a)) (hq : Tendsto q l (𝓝 b)) (hu : Tendsto u l (𝓝 t)) :
    Tendsto (fun i => mix (p i) (q i) (u i)) l (𝓝 (mix a b t)) :=
  hp.add ((hq.sub hp).mul hu)

structure Span (ρ a b : ℝ) : Prop where
  pos : 0 < ρ
  left : a ∈ openI
  right : b ∈ openI
  lt : a < b
  low : -3 ≤ ρ*X a
  high : ρ*X b ≤ 3

lemma Span.inside {ρ a b t : ℝ} (h : Span ρ a b) (ht : t ∈ T) : mix a b t ∈ openI :=
  ⟨h.left.1.trans_le (mix_range h.lt.le ht).1,(mix_range h.lt.le ht).2.trans_lt h.right.2⟩

lemma Span.bound {ρ a b t : ℝ} (h : Span ρ a b) (ht : t ∈ T) :
    ρ*X (mix a b t) ∈ Icc (-3:ℝ) 3 := by
  have hm := X_mono.monotoneOn
  exact ⟨h.low.trans (mul_le_mul_of_nonneg_left
    (hm h.left (h.inside ht) (mix_range h.lt.le ht).1) h.pos.le),
    (mul_le_mul_of_nonneg_left (hm (h.inside ht) h.right (mix_range h.lt.le ht).2)
      h.pos.le).trans h.high⟩

end Line
namespace Plan
open Line

def transport (d : Plan) (ρ a b t y : ℝ) :=
  (b-a)*d.drive ρ (mix a b t) (ρ*X (mix a b t)) y
def outside (d : Plan) (ρ a b u : ℝ) := solve (d.transport ρ a b) u
def outsideLimit (d : Plan) (u t : ℝ) := d.full u (mix (-1) 1 t)
def outsideDensity (d : Plan) (ρ a b u t : ℝ) :=
  (b-a)*d.toll ρ (mix a b t) (ρ*X (mix a b t)) (d.outside ρ a b u t)
def outsideIntegral (d : Plan) (ρ a b u : ℝ) :=
  ∫ t in (0:ℝ)..1, d.outsideDensity ρ a b u t
def densityLimit (d : Plan) (u t : ℝ) :=
  (1-(-1))*d.toll 0 (mix (-1) 1 t) 0 (d.outsideLimit u t)

structure Crossing (d : Plan) (ρ a b u : ℝ) : Prop where
  span : Span ρ a b
  solution : RegularSol (d.transport ρ a b) u (d.outside ρ a b u)
  good : ∀ t ∈ T, d.Regular ρ (mix a b t) (ρ*X (mix a b t)) (d.outside ρ a b u t)

variable {d : Plan} {a b t u y ρ : ℝ}

lemma transport_nice (ht : mix a b t ∈ openI)
    (h : d.Regular ρ (mix a b t) (ρ*X (mix a b t)) y) : Nice (d.transport ρ a b) (t,y) := by
  let m := fun p : Plane => mix a b p.1
  have hm : ContDiffAt ℝ 1 m (t,y) := by unfold m mix; fun_prop
  have hx := (smooth_X ht).comp (f := m) (t,y) hm
  let arg := fun p : Plane => (ρ,m p,ρ*X (m p),p.2)
  have hg : ContDiffAt ℝ 1 arg (t,y) :=
    contDiffAt_const.prodMk (hm.prodMk ((contDiffAt_const.mul hx).prodMk contDiffAt_snd))
  have hd := (regular_local h).2.drive.comp (f := arg) (t,y) hg
  exact (contDiffAt_const (c := b-a)).mul hd

lemma transport_limit_cont (d : Plan) (hc : 1 < d.c) :
    Continuous (uncurry (d.transport 0 (-1) 1)) := by
  let arg := fun p : Plane => ((0:ℝ),mix (-1) 1 p.1,(0:ℝ),p.2)
  have harg : Continuous arg := by unfold arg mix; fun_prop
  have h : Continuous (unpack d.drive ∘ arg) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    exact (regular_local (d.regular_zero hc _ _)).2.drive.continuousAt.comp
      (f := arg) (harg.continuousAt (x := p))
  unfold uncurry transport
  simp only [zero_mul]
  exact continuous_const.mul h

lemma transport_limit_lip (d : Plan) (hc : 1 < d.c) :
    ∃ C, ∀ t ∈ T, LipschitzWith C (d.transport 0 (-1) 1 t) := by
  let m := mix (-1) 1
  let B₁ := fun t => (1-(-1))*d.pace 0 (m t) 0 0 * (2*d.M 0 (m t) 0 0)
  have hB : Continuous B₁ := by
    have ha := smooth_w.continuous
    have hb := smooth_B.continuous
    have hg := d.continuous_G₀
    have hc' := smooth_C.continuous
    simp only [B₁,d.pace_zero,M,m,mix]
    fun_prop (disch := exact fun _ => (d.G₀_pos hc _).ne')
  apply lip_affine hB.continuousOn LipschitzWith.id
  intro t _ x y
  simp only [transport,zero_mul,drive,V,B₁,m,M,Yz,Z,Q,rad,K,pace,G,id_eq]
  ring_nf

lemma outside_cont (d : Plan) (hc : 1 < d.c) (u : ℝ) : Continuous (d.outsideLimit u) :=
  (d.full_cont hc u).comp (show Continuous (mix (-1) 1) by unfold mix; fun_prop)

lemma limit_sol (d : Plan) (hc : 1 < d.c) (u : ℝ) :
    Sol (d.transport 0 (-1) 1) u (d.outsideLimit u) := by
  refine ⟨by simp [outsideLimit],?_⟩
  have hh := d.outside_cont hc u
  have h := (d.transport_limit_cont hc).comp (continuous_id.prodMk hh)
  apply within_endpoints hh.continuousOn h.continuousOn
  intro t ht
  apply ((d.full_deriv hc (mix_open ht) u).comp t (mix_deriv (-1) 1 t)).congr_deriv
  simp only [comp_apply,uncurry_apply_pair,id_eq,transport,outsideLimit,zero_mul,mul_comm]

lemma density_cont (d : Plan) (hc : 1 < d.c) (u : ℝ) : Continuous (d.densityLimit u) := by
  let arg := fun t : ℝ => ((0:ℝ),mix (-1) 1 t,(0:ℝ),d.outsideLimit u t)
  have hx := d.outside_cont hc u
  have harg : Continuous arg := by unfold arg mix; fun_prop
  have h : Continuous (unpack d.toll ∘ arg) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact (regular_local (d.regular_zero hc _ _)).2.toll.continuousAt.comp
      (f := arg) (harg.continuousAt (x := t))
  exact continuous_const.mul h

lemma density_integral (d : Plan) (hc : 1 < d.c) (u : ℝ) :
    (∫ t in (0:ℝ)..1, d.densityLimit u t) = d.logGain := by
  have hp := (d.primitive_cont hc).comp (show Continuous (mix (-1) 1) by unfold mix; fun_prop)
  have h : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (d.primitive ∘ mix (-1) 1) (d.densityLimit u t) t := by
    intro t ht
    apply ((d.primitive_deriv hc (mix_open ht) (d.outsideLimit u t)).comp t
      (mix_deriv (-1) 1 t)).congr_deriv
    exact mul_comm _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hp.continuousOn h
    ((d.density_cont hc u).intervalIntegrable _ _)]
  simp [d.primitive_right hc]

end Plan
end I41.Lower
