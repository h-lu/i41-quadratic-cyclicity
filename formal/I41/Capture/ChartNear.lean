module

public import I41.Capture.Proximity

@[expose] public section

/-! A small spherical residual controls the chart uniformly, including
heights arbitrarily close to the equator. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41.Capture
open Circuit I41.Finite

variable {b : Block} {Γ : Orbit} {v z ε η : ℝ} {p : Plane}

def CloseChart (b : Block) (ε : ℝ) (Γ : Orbit) :=
  ∀ p ∈ Γ, 0 < p.2 → |V p| ≤ 2*b.δ → Z p ≤ 2*b.top → |Z p-zΓ (V p)| < ε

lemma zΓ_nonneg (v : ℝ) : 0 ≤ zΓ v := by
  rcases eq_or_ne v 0 with h|h
  · simp [h,zΓ]
  exact (zΓ_pos h).le

lemma top_le (b : Block) : b.top ≤ b.δ := by
  unfold Block.top;nlinarith only [mul_le_mul_of_nonneg_right b.κsmall b.δpos.le,b.δpos]

lemma zΓ_small (hv : |v| ≤ 2*b.δ) : zΓ v < b.top/2 := by
  have hh : v^2 ≤ (2*b.δ)^2 := sq_le_sq.mpr (hv.trans (le_abs_self _))
  nlinarith only [hh,zΓ_eq v,b.width,sq_nonneg (zΓ v),b.top_pos]

lemma defect_chart (hz : 0 < z) (v : ℝ) :
    defect (affine v z) = (z*(z+2)-v^2)/(z^2+v^2+1) := by
  rw [defect_eq,affine]
  dsimp only
  have h : 0 < z^2+v^2+1 := by positivity
  field_simp;ring

lemma zΓ_approx (hz : 0 < z) (hu : z ≤ 1) (hv : |v| ≤ 1) :
    |z-zΓ v| ≤ 3*|defect (affine v z)| := by
  have hs : v^2 ≤ 1^2 := sq_le_sq.mpr (hv.trans (le_abs_self _))
  have hr : z^2+v^2+1 ≤ 3 := by nlinarith only [hs,hu,hz]
  have he : z*(z+2)-v^2 = (z-zΓ v)*(z+zΓ v+2) := by
    linear_combination zΓ_eq v
  have hp : 1 ≤ z+zΓ v+2 := by linarith only [hz,zΓ_nonneg v]
  have hh := mul_le_mul_of_nonneg_left hp (abs_nonneg (z-zΓ v))
  have ha : 0 < z^2+v^2+1 := by positivity
  have hm := mul_le_mul_of_nonneg_left hr (abs_nonneg (defect (affine v z)))
  have h : |defect (affine v z)| *(z^2+v^2+1) = |z-zΓ v| *(z+zΓ v+2) := by
    rw [defect_chart hz,he,abs_div,abs_mul,abs_of_pos ha,abs_of_pos (zero_lt_one.trans_le hp),
      div_mul_cancel₀ _ ha.ne']
  linarith only [hm,hh,h]

lemma close_chart (b : Block) (hε : 0 < ε) :
    ∃ η > 0, ∀ Γ, Near η Γ → CloseChart b ε Γ := by
  obtain ⟨η,hη,h⟩ := defect_small (show 0 < ε/3 by positivity)
  refine ⟨η,hη,fun Γ hΓ p hp hy hv hz => ?_⟩
  have h₁ := zΓ_approx (v:=V p) (z:=Z p) (one_div_pos.mpr hy)
    (hz.trans (by linarith only [top_le b,b.small])) (hv.trans (by linarith only [b.small]))
  rw [affine_chart hy] at h₁
  linarith only [h₁,h Γ hΓ p hp]

lemma CloseChart.low (hc : CloseChart b ε Γ) (he : ε ≤ b.top/2)
    (hp : p ∈ Γ) (hy : 0 < p.2) (hv : |V p| ≤ 2*b.δ) (hz : Z p ≤ 2*b.top) :
    Z p < b.top := by
  have h := (abs_lt.mp (hc p hp hy hv hz)).2
  linarith only [h,zΓ_small hv,he]

lemma CloseChart.roof (hc : CloseChart b ε Γ) (he : ε ≤ b.top/2) : NoRoof b Γ := by
  intro p hp hy hv hz
  have h := hc.low he hp hy ((abs_le.mpr hv).trans
    (show b.δ ≤ 2*b.δ by linarith only [b.δpos])) hz.le
  linarith only [h,hz,b.top_pos]

def gap {b : Block} (k : Face b) := min (zΓ b.δ-k.l) (k.r-zΓ b.δ)
lemma gap_pos (k : Face b) : 0 < gap k := lt_min (sub_pos.mpr k.left) (sub_pos.mpr k.right)

lemma gap_mem {k : Face b} (he : ε ≤ gap k) (hz : |z-zΓ b.δ| < ε) : z ∈ k.core := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp he
  constructor <;> linarith only [(abs_lt.mp hz).1,(abs_lt.mp hz).2,h₁,h₂]

lemma CloseChart.window {w : Windows b} (hc : CloseChart b ε Γ) (he : ε ≤ gap w.minus) :
    LeftWindow w Γ := by
  intro p hp hy hv hz
  have hl : |V p| ≤ 2*b.δ := by rw [hv,abs_neg,abs_of_pos b.δpos];linarith only [b.δpos]
  have h := hc p hp hy hl hz
  rw [hv,zΓ_neg] at h
  exact gap_mem he h

end I41.Capture
