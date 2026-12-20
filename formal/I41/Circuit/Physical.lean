module

public import I41.Circuit.Interval

@[expose] public section

/-! Positive physical time through the chart, in the polynomial field (2.2).
The two complete lines carrying the sections are avoided at intermediate times. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Circuit
open Lower

def sides (b : Block) : Set Plane :=
  {p | p.1 = b.δ * p.2 ∨ p.1 = -b.δ * p.2}

def corridor (b : Block) : Set Plane :=
  {p | 0 < p.2 ∧ (p.1/p.2,1/p.2) ∈ b.box}

def segment (b : Block) (u : ℝ → ℝ) (t : ℝ) := affine (b.x t) (u t)
def pace (b : Block) (θ : Params) (u : ℝ → ℝ) (t : ℝ) :=
  2*b.δ*u t / D θ (b.x t) (u t)

variable {b : Block} {θ : Params} {a t : ℝ} {u : ℝ → ℝ}

lemma Graph.point_ode (p : Graph b θ a u) (ht : t ∈ T) :
    HasDerivWithinAt (segment b u) (pace b θ u t • (field θ).eval (segment b u t)) T t := by
  have hz := p.positive t ht
  have hd := p.speed t ht
  have hx := (b.x_deriv t).hasDerivWithinAt.div (p.ode t ht) hz.ne'
  have hy := (hasDerivWithinAt_const t T (1:ℝ)).div (p.ode t ht) hz.ne'
  obtain ⟨h₁,h₂⟩ := raw_eval θ (b.x t) (u t) hz.ne'
  have hg : G θ (b.x t) (u t) = u t ^ 2 * ((field θ).eval (affine (b.x t) (u t))).2 := by
    apply mul_left_cancel₀ hz.ne'
    linear_combination -h₂
  apply (hx.prodMk hy).congr_deriv
  apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,segment,pace,velocity]
  · field_simp
    linear_combination b.δ*h₁ + b.δ*b.x t*hg
  · field_simp
    linear_combination 2*b.δ*hg

lemma Graph.pace_cont (p : Graph b θ a u) : ContinuousOn (pace b θ u) T := by
  have := p.cont
  unfold pace
  have hD : ContinuousOn (fun t => D θ (b.x t) (u t)) T := by
    unfold D M ell Block.x; fun_prop
  exact (continuousOn_const.mul p.cont).div hD (fun t ht => (p.speed t ht).ne')

lemma Graph.pace_pos (p : Graph b θ a u) (ht : t ∈ T) : 0 < pace b θ u t :=
  div_pos (mul_pos (mul_pos (by norm_num) b.δpos) (p.positive t ht)) (p.speed t ht)

lemma Graph.avoids (p : Graph b θ a u) (ht : t ∈ Ioo 0 1) : segment b u t ∉ sides b := by
  have hz := p.positive _ (Ioo_subset_Icc_self ht)
  have h : b.x t ∈ Ioo (-b.δ) b.δ := by
    unfold Block.x
    constructor <;> nlinarith [ht.1,ht.2,b.δpos]
  rintro (h₁|h₂)
  · apply h.2.ne
    simp only [segment,affine] at h₁
    field_simp at h₁
    exact h₁
  · apply h.1.ne'
    simp only [segment,affine] at h₂
    field_simp at h₂
    exact h₂

lemma Graph.in_corridor (p : Graph b θ a u) (g : Good b θ) (ha : a ≤ b.top) (ht : t ∈ T) :
    segment b u t ∈ corridor b := by
  have hz := p.positive _ ht
  have he : (segment b u t).1 / (segment b u t).2 = b.x t := by
    simp only [segment,affine]; field_simp
  have he' : 1 / (segment b u t).2 = u t := by simp [segment,affine]
  refine ⟨one_div_pos.mpr hz,?_⟩
  rw [he,he']
  exact ⟨b.x_mem ht,hz.le,(bounded_graph g p ha t ht).le⟩

theorem Through.physical (p : Through b θ a) (g : Good b θ) :
    Ride (field θ) (corridor b) (sides b) (fun _ => 0)
      (affine b.δ a) (affine (-b.δ) (exitHeight b θ a)) (segment b (path b θ a) '' T) 0 := by
  have h := p.graph g
  have hr := ride_of_param (F := field θ) (D := corridor b) (Q := sides b)
    (cost := fun _ => 0) (γ := segment b (path b θ a)) continuousOn_const h.pace_cont
    (fun _ ht => h.pace_pos ht) (fun _ ht => h.in_corridor g p.1.2 ht)
    (fun _ ht => h.point_ode ht) (fun _ ht => h.avoids ht)
  simpa only [show segment b (path b θ a) 0 = affine b.δ a by simp [segment,h.init],
    show segment b (path b θ a) 1 = affine (-b.δ) (exitHeight b θ a) by simp [segment,exitHeight],
    mul_zero,intervalIntegral.integral_zero] using hr


end I41.Circuit
