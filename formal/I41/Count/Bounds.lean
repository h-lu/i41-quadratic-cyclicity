module

public import I41.Count.Polynomial

@[expose] public section

/-! Uniform coefficient bounds on a fixed neighbourhood in v, chosen
before narrowing the five-parameter neighbourhood. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
open Circuit

structure Normal (θ : Params) (v : ℝ) : Prop where
  ell : Circuit.ell θ v ∈ Ioo (1/2) 2
  sec : 1/2 < secant θ (pivot θ) v
  p₁ : 1/2 < P₁ θ (pivot θ)
  small : |k θ v| < 2
  weight : wt θ (pivot θ) v ∈ Ioo (99/100) (101/100)
  dw : |wtV θ (pivot θ) v| < 10
  c : coeff θ (pivot θ) v ∈ Ioo (5/2) (7/2)
  dc : |coeffV θ (pivot θ) v| < 10
  ddc : |coeffVV θ (pivot θ) v| < 100

private lemma centered {F : Params × ℝ → ℝ} {s : Set ℝ}
    (hf : ContinuousAt F (Circuit.center,0)) (hs : IsOpen s) (h : F (Circuit.center,0) ∈ s) :
    ∀ᶠ p in 𝓝 (Circuit.center,(0:ℝ)), F p ∈ s := hf (hs.mem_nhds h)

set_option maxHeartbeats 800000 in
lemma normal_joint : ∀ᶠ p : Params × ℝ in 𝓝 (Circuit.center,0), Normal p.1 p.2 := by
  let o := (Circuit.center,(0:ℝ))
  have hu : ContinuousAt (fun q : Params × ℝ => pivot q.1) o :=
    (show ContinuousAt pivot ((fun q : Params × ℝ => q.1) o) by
      change ContinuousAt pivot Circuit.center
      rw [ContinuousAt,pivot_center]; exact pivot_lim).comp (f := Prod.fst) (x := o) continuousAt_fst
  have he : ContinuousAt (fun q : Params × ℝ => ell q.1 q.2) o := by unfold ell; fun_prop
  have hs : ContinuousAt (fun q : Params × ℝ => secant q.1 (pivot q.1) q.2) o := by
    unfold secant P₁ P₂ p₁ p₂ p₃; fun_prop
  have hp : ContinuousAt (fun q : Params × ℝ => P₁ q.1 (pivot q.1)) o := by
    unfold P₁ p₁ p₂ p₃; fun_prop
  have he' : ell o.1 o.2 ≠ 0 := by simp [o,ell]
  have hs' : secant o.1 (pivot o.1) o.2 ≠ 0 := by simp [o,secant_center]
  have hp' : P₁ o.1 (pivot o.1) ≠ 0 := by simp only [o,pivot_center]; simp [P₁,p₁,Circuit.center]
  have hk : ContinuousAt (fun q : Params × ℝ => |k q.1 q.2|) o := by
    unfold k S; fun_prop (disch := exact he')
  have hd : ContinuousAt (fun q : Params × ℝ => pole q.1 (pivot q.1)) o := by
    unfold pole Q ell M; fun_prop (disch := exact hp')
  have hl : ContinuousAt (fun q : Params × ℝ => common q.1 (pivot q.1)) o := by
    unfold common Q₁ P₂ q₁ q₂ q₃ p₂ p₃; fun_prop (disch := exact hp')
  have hw : ContinuousAt (fun q : Params × ℝ => wt q.1 (pivot q.1) q.2) o :=
    hs.div (he.pow 2) (pow_ne_zero _ he')
  have hse : ContinuousAt (fun q : Params × ℝ => secV q.1 (pivot q.1) q.2) o := by
    unfold secV P₂ p₂ p₃; fun_prop
  have hdw : ContinuousAt (fun q : Params × ℝ => |wtV q.1 (pivot q.1) q.2|) o := by
    unfold wtV; fun_prop (disch := exact pow_ne_zero _ he')
  have hc : ContinuousAt (fun q : Params × ℝ => coeff q.1 (pivot q.1) q.2) o := by
    unfold coeff numerator Q₂ q₂ q₃ P₂ p₂ p₃; fun_prop (disch := exact hs')
  have hdc : ContinuousAt (fun q : Params × ℝ => coeffV q.1 (pivot q.1) q.2) o := by
    unfold coeffV q₃ p₃; fun_prop (disch := exact hs')
  have hddc : ContinuousAt (fun q : Params × ℝ => |coeffVV q.1 (pivot q.1) q.2|) o := by
    unfold coeffVV p₃; fun_prop (disch := exact hs')
  have hc₀ : coeff Circuit.center 0 0 = 3 := by
    norm_num [coeff,numerator,secant_center,Q₂,q₂,p₃,P₂,p₂,Circuit.center,secant,P₁,p₁]
  have hsv : secV Circuit.center 0 0 = 0 := by simp [secV,P₂,p₂,Circuit.center]
  have h₁ := centered he (isOpen_Ioo (a := 1/2) (b := 2)) (by norm_num [ell])
  have h₂ := hs.tendsto.eventually_const_lt
    (show 1/2 < secant o.1 (pivot o.1) o.2 by simp [o,secant_center]; norm_num)
  have h₃ := hp.tendsto.eventually_const_lt (show 1/2 < P₁ o.1 (pivot o.1)
    by simp only [o,pivot_center]; norm_num [P₁,p₁,Circuit.center])
  have h₄ := hk.tendsto.eventually_lt_const (show |k o.1 o.2| < 2 by norm_num [o,k,S])
  have h₅ := centered hw (isOpen_Ioo (a := 99/100) (b := 101/100))
    (by norm_num [wt,ell,secant_center])
  have h₆ := hdw.tendsto.eventually_lt_const (show |wtV o.1 (pivot o.1) o.2| < 10 by
    simp only [o,pivot_center,wtV,secant_center,hsv]
    norm_num [ell,Circuit.center])
  have h₇ := centered hc (isOpen_Ioo (a := 5/2) (b := 7/2)) (by norm_num [pivot_center,hc₀])
  have h₈ := hdc.abs.tendsto.eventually_lt_const (show |coeffV o.1 (pivot o.1) o.2| < 10 by
    simp only [o,pivot_center,coeffV,hc₀,hsv,secant_center]
    norm_num [q₃,p₃,Circuit.center])
  have h₉ := hddc.tendsto.eventually_lt_const (show |coeffVV o.1 (pivot o.1) o.2| < 100 by
    simp only [o,pivot_center,coeffVV,hc₀,hsv,secant_center]
    norm_num [p₃,Circuit.center])
  filter_upwards [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉] with p h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩

lemma normal_radius : ∃ r > 0, ∀ᶠ θ in 𝓝 Circuit.center,
    ∀ v : ℝ, |v| < r → Normal θ v := by
  have h := normal_joint
  rw [nhds_prod_eq] at h
  obtain ⟨p,hp,q,hq,h⟩ := eventually_prod_iff.mp h
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp hq
  exact ⟨r,hr,hp.mono fun _ ht v hv => h ht (hh (by simpa [Real.dist_eq]))⟩



/-- The radius condition refers solely to the fixed block. -/
def Small (b : Block) := 2*b.δ ≤ (1/10:ℝ)^100 ∧
  ∀ᶠ θ in 𝓝 Circuit.center, ∀ v ∈ b.span, Normal θ v

lemma small_blocks : ∃ r > 0, ∀ b : Block, b.δ ≤ r → Small b := by
  obtain ⟨r,hr,hn⟩ := normal_radius
  refine ⟨min (r/2) ((1/10:ℝ)^100/2),by positivity,?_⟩
  intro b hb
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hb
  exact ⟨by linarith only [h₂],hn.mono fun θ h v hv =>
    h v ((abs_le.mpr hv).trans_lt (by linarith))⟩

lemma exists_small : Nonempty {b : Block // Small b} := by
  obtain ⟨r,hr,h⟩ := small_blocks
  let b : Block := ⟨1/100,min r (1/100/1000),by norm_num,le_rfl,by positivity,min_le_right _ _⟩
  exact ⟨b,h b (min_le_left _ _)⟩

set_option maxRecDepth 4096

structure Regular (b : Block) (θ : Params) : Prop extends Good b θ where
  short : 2*b.δ ≤ (1/10:ℝ)^100
  normalized : ∀ v ∈ b.span, Normal θ v
  central : |pivot θ| < b.δ/2
  vanishing : P θ (pivot θ) = 0
  common_small : |lin θ| < (1/10:ℝ)^100

lemma Small.regular {b : Block} (hb : Small b) : ∀ᶠ θ in 𝓝 Circuit.center, Regular b θ := by
  have hc := Metric.tendsto_nhds.mp pivot_lim _ (half_pos b.δpos)
  have hl := Metric.tendsto_nhds.mp small_coeff.2.2 ((1/10:ℝ)^100) (by positivity)
  filter_upwards [good_near b,hb.2,hc,pivot_eq,hl] with θ hg hn hp hq hl
  exact ⟨hg,hb.1,hn,by simpa [Real.dist_eq] using hp,hq.2,by simpa only [Real.dist_eq,sub_zero] using hl⟩

lemma Regular.pivot_mem {b : Block} {θ : Params} (h : Regular b θ) : pivot θ ∈ b.span :=
  abs_le.mp (h.central.le.trans (half_le_self b.δpos.le))

lemma Regular.unique {b : Block} {θ : Params} (h : Regular b θ) {v : ℝ} (hv : v ∈ b.span) :
    P θ v = 0 ↔ v = pivot θ := by
  rw [P_increment θ (pivot θ),h.vanishing,zero_add,mul_eq_zero,sub_eq_zero,
    or_iff_left (show secant θ (pivot θ) v ≠ 0 from
      ne_of_gt (lt_trans (by norm_num) (h.normalized _ hv).sec))]


end I41.Count
