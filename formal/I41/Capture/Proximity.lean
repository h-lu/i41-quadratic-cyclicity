module

public import I41.Capture.Multiplicity
public import I41.ConvexCapture

@[expose] public section

/-! The two Hausdorff inclusions, expressed using the dense affine
arc in canonical coordinates. The same spherical metric is used at
finite points and in the chart at infinity. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41.Capture
open Circuit I41.Finite

def mark (x : ℝ) := poincareEmbed (Lower.curve 1 x)

structure Near (ε : ℝ) (Γ : Orbit) : Prop where
  forward : ∀ p ∈ Γ, ∃ x, dist (poincareEmbed p) (mark x) < ε
  reverse : ∀ x, ∃ p ∈ Γ, dist (poincareEmbed p) (mark x) < ε

def residual (p : PoincareDisc) := 2*p.val 1*p.val 2+p.val 2^2-p.val 0^2
def defect (p : Plane) := residual (poincareEmbed p)

lemma residual_cont : Continuous residual := by
  exact (((continuous_const.mul (continuous_coord 1)).mul (continuous_coord 2)).add
    ((continuous_coord 2).pow 2)).sub ((continuous_coord 0).pow 2)

lemma defect_eq (p : Plane) :
    defect p = (2*p.2+1-p.1^2)/(1+p.1^2+p.2^2) := by
  let a := 1+p.1^2+p.2^2
  have ha : 0 < a := by unfold a;positivity
  have hs := sq_sqrt ha.le
  change 2*(p.2/√a)*(1/√a)+(1/√a)^2-(p.1/√a)^2 = (2*p.2+1-p.1^2)/a
  have hr := sqrt_pos_of_pos ha
  field_simp
  linear_combination -(2*p.2+1-p.1^2)*hs

lemma mark_zero (x : ℝ) : residual (mark x) = 0 := by
  change defect (Lower.curve 1 x) = 0
  rw [defect_eq,Lower.curve]
  dsimp only
  rw [show 2*((x^2-1)/2)+1-x^2 = 0 by ring,zero_div]

variable {ε η : ℝ} {Γ : Orbit} {b : Block} {θ : Params}

lemma Near.mono (p : Near ε Γ) (h : ε ≤ η) : Near η Γ := by
  constructor
  · intro u hu
    obtain ⟨v,hv⟩ := p.forward u hu
    exact ⟨v,hv.trans_le h⟩
  · intro x
    obtain ⟨v,hv,he⟩ := p.reverse x
    exact ⟨v,hv,he.trans_le h⟩

lemma defect_small (hε : 0 < ε) :
    ∃ η > 0, ∀ Γ, Near η Γ → ∀ p ∈ Γ, |defect p| < ε := by
  have hu := CompactSpace.uniformContinuous_of_continuous residual_cont
  obtain ⟨d,hd,H⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  refine ⟨d,hd,fun Γ h p hp => ?_⟩
  obtain ⟨x,hx⟩ := h.forward p hp
  have hv := H hx
  rw [Real.dist_eq,mark_zero,sub_zero] at hv
  exact hv

lemma visits {P : Plane → Prop} {x : ℝ} (h : ∀ᶠ p in 𝓝 (Lower.curve 1 x), P p) :
    ∃ η > 0, ∀ Γ, Near η Γ → ∃ p ∈ Γ, P p := by
  have hp : ContinuousAt project (mark x) :=
    project_continuousAt (poincareEmbed_val_2_pos _).ne'
  have ht : Tendsto project (𝓝 (mark x)) (𝓝 (Lower.curve 1 x)) := by
    simpa only [mark,project_embed] using hp.tendsto
  obtain ⟨d,hd,hD⟩ := Metric.eventually_nhds_iff.mp (ht.eventually h)
  refine ⟨d,hd,fun Γ q => ?_⟩
  obtain ⟨p,hp',he⟩ := q.reverse x
  exact ⟨p,hp',by simpa only [project_embed] using hD he⟩

lemma defect_center (x z : ℝ) :
    defect (point Circuit.center x z) = 0 ↔ z = x^2/2 := by
  rw [defect_eq,div_eq_zero_iff]
  have h : 0 < 1+(point Circuit.center x z).1^2+(point Circuit.center x z).2^2 := by positivity
  rw [or_iff_left h.ne',point,n_center]
  dsimp only [X]
  constructor <;> intro he <;> linarith only [he]

lemma point_aux (p : Plane) (f : Transfer) (h : ContinuousAt (uncurry f) (Circuit.center,p.1)) :
    ContinuousAt (fun q : Params × Plane => (X q.2.1,f q.1 q.2.1-q.2.2)) (Circuit.center,p) := by
  have hi : ContinuousAt (fun q : Params × Plane => (q.1,q.2.1)) (Circuit.center,p) := by fun_prop
  have hn := h.comp (g:=uncurry f) (f:=fun q : Params × Plane => (q.1,q.2.1)) hi
  exact (show ContinuousAt (fun q : Params × Plane => X q.2.1) (Circuit.center,p) by unfold X;fun_prop).prodMk
    (hn.sub (continuousAt_snd.snd))

lemma point_cont (p : Plane) :
    ContinuousAt (fun q : Params × Plane => point q.1 q.2.1 q.2.2) (Circuit.center,p) :=
  point_aux p Finite.n (safe_center p.1 p.2).n_cd.continuousAt

lemma compact_neck : ∃ η > 0, ∀ᶠ θ in 𝓝 Circuit.center, ∀ p ∈ square,
    |defect (point θ p.1 p.2)| < η → |p.2-p.1^2/2| < target/2 := by
  let test (q : (Params × ℝ) × Plane) := |defect (point q.1.1 q.2.1 q.2.2)|
  have H : ∀ᶠ k : Params × ℝ in 𝓝 (Circuit.center,0), ∀ p ∈ square,
      k.2 < test (k,p) ∨ |p.2-p.1^2/2| < target/2 := by
    refine uniform_near (isCompact_Icc.prod isCompact_Icc) fun p hp => ?_
    by_cases he : p.2 = p.1^2/2
    · have hc : ContinuousAt (fun q : (Params × ℝ) × Plane => |q.2.2-q.2.1^2/2|)
          ((Circuit.center,0),p) := by fun_prop
      have hv : |p.2-p.1^2/2| < target/2 := by rw [he,sub_self,abs_zero]; exact half_pos target_pos
      exact (hc.tendsto.eventually_lt_const hv).mono fun _ h => Or.inr h
    · have hi : ContinuousAt (fun q : (Params × ℝ) × Plane => (q.1.1,q.2)) ((Circuit.center,0),p) := by fun_prop
      have hc : ContinuousAt test ((Circuit.center,0),p) := by
        have hq := (point_cont p).comp (f:=fun q : (Params × ℝ) × Plane => (q.1.1,q.2)) hi
        exact (residual_cont.comp (continuous_poincareEmbed)).continuousAt.comp hq |>.abs
      have hu : 0 < test ((Circuit.center,0),p) :=
        abs_pos.mpr (mt (defect_center _ _).mp he)
      have ht : ContinuousAt (fun q : (Params × ℝ) × Plane => q.1.2) ((Circuit.center,0),p) := by fun_prop
      exact (ht.tendsto.eventually_lt hc.tendsto hu).mono fun _ h => Or.inl h
  rw [nhds_prod_eq] at H
  obtain ⟨a,ha,c,hc,hac⟩ := eventually_prod_iff.mp H
  obtain ⟨η,hη,hη'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (hc.filter_mono (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))).exists
  exact ⟨η,hη,ha.mono fun θ hθ p hp he => (hac hθ hη' p hp).resolve_left (not_lt.mpr he.le)⟩

lemma enclosed_near :
    ∃ η > 0, ∀ᶠ θ in 𝓝 Circuit.center, ∀ Γ, Near η Γ → Enclosed θ Γ := by
  obtain ⟨ε,hε,h⟩ := compact_neck
  obtain ⟨η,hη,hD⟩ := defect_small hε
  have ha : ∀ᶠ p in 𝓝 (Lower.curve 1 0), rad < abscissa p := by
    have hc : Continuous abscissa := by unfold abscissa;fun_prop
    exact hc.continuousAt.tendsto.eventually_const_lt (show rad < abscissa (Lower.curve 1 0)
      by norm_num [abscissa,rad,Lower.curve])
  obtain ⟨d,hd,hv⟩ := visits ha
  refine ⟨min η d,lt_min hη hd,?_⟩
  filter_upwards [h] with θ hθ Γ hΓ
  have H (p : Plane) (hp : p ∈ Γ) (hx : abscissa p ∈ Finite.inner)
      (hz : |Finite.height θ p| ≤ rad) :
      |Finite.height θ p-(abscissa p)^2/2| < target/2 := by
    apply hθ (abscissa p,Finite.height θ p) ⟨hx,abs_le.mp hz⟩
    change |defect (point θ (p.1+1) (Finite.height θ p))| < ε
    rw [point_inverse]
    exact hD Γ (hΓ.mono (min_le_left _ _)) p hp
  refine ⟨?_,?_,hv Γ (hΓ.mono (min_le_right _ _))⟩
  · intro p hp hx he
    have hu := abs_lt.mp (H p hp hx he.le)
    have hx' := sq_le_sq.mpr ((abs_le.mpr hx).trans (le_abs_self _))
    rcases (abs_eq (rad_pos.le)).mp he with h₁|h₁ <;>
      norm_num [target,rad] at h₁ hu hx' <;>
      linarith only [h₁,hu.1,hu.2,hx',sq_nonneg (abscissa p)]
  · intro p hp hx hz
    have hu := (abs_lt.mp (H p hp (by rw [hx];exact left_inner) hz)).1
    rw [hx,neg_sq] at hu
    unfold target at hu
    linarith only [hu,sq_pos_of_pos rad_pos]

end I41.Capture
