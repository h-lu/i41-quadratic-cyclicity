module

public import I41.Lower.Clock
public import I41.Lower.Coordinates

@[expose] public section

/-! Five parameters and the unmodified time-rescaled chart in v4 §2.
The definition of through passage includes neither graph regularity nor
any sign condition on the horizontal speed. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Circuit
open Lower

abbrev Params := Fin 5 → ℝ
def center : Params := ![1,1,0,0,0]

def field (θ : Params) : QuadField :=
  ⟨0,θ 0,-1,1,θ 3 + θ 4,θ 2, 0,θ 1,0,1,1,θ 4⟩

lemma field_center : field center = canonical 1 := by simp [field,center,canonical]

lemma field_eval (θ : Params) (X Y : ℝ) :
    (field θ).eval (X,Y) =
    (θ 0*X-Y+X^2+(θ 3+θ 4)*X*Y+θ 2*Y^2,
     θ 1*X+X^2+X*Y+θ 4*Y^2) := by
  apply Prod.ext <;> dsimp [field,QuadField.eval] <;> ring

def M (θ : Params) (v : ℝ) := v^3-θ 3*v-θ 2
def ell (θ : Params) (v : ℝ) := 1-θ 0*v+θ 1*v^2
def R (θ : Params) (v : ℝ) := θ 4+v+v^2
def S (θ : Params) (v : ℝ) := θ 1*v
def D (θ : Params) (v z : ℝ) := M θ v + ell θ v*z
def G (θ : Params) (v z : ℝ) := R θ v + S θ v*z
def Dv (θ : Params) (v z : ℝ) := 3*v^2-θ 3+(-θ 0+2*θ 1*v)*z
def Gv (θ : Params) (v z : ℝ) := 1+2*v+θ 1*z
def raw (θ : Params) (p : Plane) : Plane := (-D θ p.1 p.2,-p.2*G θ p.1 p.2)
def affine (v z : ℝ) : Plane := (v/z,1/z)

lemma raw_smooth (θ : Params) : ContDiff ℝ 1 (raw θ) := by
  unfold raw D G M ell R S
  fun_prop

lemma raw_eval (θ : Params) (v z : ℝ) (hz : z ≠ 0) :
    -D θ v z = z^2 * (((field θ).eval (affine v z)).1-v*((field θ).eval (affine v z)).2) ∧
    -z*G θ v z = -z^3 * ((field θ).eval (affine v z)).2 := by
  rw [affine,field_eval]
  dsimp [D,G,M,ell,R,S]
  constructor <;> field_simp <;> ring

def zΓ (v : ℝ) := √(1+v^2)-1

lemma zΓ_eq (v : ℝ) : zΓ v * (zΓ v + 2) = v^2 := by
  unfold zΓ
  nlinarith [sq_sqrt (show 0 ≤ 1+v^2 by positivity)]

lemma zΓ_neg (v : ℝ) : zΓ (-v) = zΓ v := by simp [zΓ]

lemma zΓ_pos {v : ℝ} (hv : v ≠ 0) : 0 < zΓ v := by
  obtain h := zΓ_eq v
  have hs : 0 ≤ zΓ v + 2 := by unfold zΓ; linarith [sqrt_nonneg (1+v^2)]
  exact pos_of_mul_pos_left (h.symm ▸ sq_pos_of_ne_zero hv : 0 < zΓ v * (zΓ v + 2)) hs

lemma affine_zΓ {v : ℝ} (hv : v ≠ 0) : affine v (zΓ v) = curve 1 (v/zΓ v) := by
  refine Prod.ext rfl ?_
  dsimp [affine,curve]
  have := (zΓ_pos hv).ne'
  field_simp
  nlinarith [zΓ_eq v]

structure Block where
  κ : ℝ
  δ : ℝ
  κpos : 0 < κ
  κsmall : κ ≤ 1/100
  δpos : 0 < δ
  δsmall : δ ≤ κ/1000

namespace Block
variable (b : Block)
def top : ℝ := b.κ*b.δ
def span := Icc (-b.δ) b.δ
def box := b.span ×ˢ Icc 0 (2*b.top)
lemma top_pos : 0 < b.top := mul_pos b.κpos b.δpos
lemma small : b.δ ≤ 1/1000 := by linarith [b.δsmall,b.κsmall]
lemma width : 16*b.δ^2 < b.top/2 := by
  unfold top
  nlinarith [mul_le_mul_of_nonneg_right b.δsmall b.δpos.le,b.δpos]
lemma zΓ_lt : zΓ b.δ < b.top/2 := by
  nlinarith [b.width,zΓ_eq b.δ,sq_nonneg (zΓ b.δ),b.δpos]
lemma span_right : b.δ ∈ b.span := ⟨by linarith [b.δpos],le_rfl⟩
lemma span_left : -b.δ ∈ b.span := ⟨le_rfl,by linarith [b.δpos]⟩
lemma box_compact : IsCompact b.box := isCompact_Icc.prod isCompact_Icc
lemma box_convex : Convex ℝ b.box := (convex_Icc _ _).prod (convex_Icc _ _)
end Block

/-- Parameter restrictions will be established on an open neighbourhood of
the base for each fixed block. -/
structure Good (b : Block) (θ : Params) : Prop where
  right : 0 < M θ b.δ
  high : ∀ v ∈ b.span, 3/4 < ell θ v ∧ |M θ v| < b.top/8
  sign : ∀ v ∈ b.span, ∀ z ∈ Icc 0 (2*b.top), 0 < Gv θ v z ∧ |G θ v z| < 4*b.δ
  faces : ∀ z ∈ Icc 0 (2*b.top), 0 < G θ b.δ z ∧ G θ (-b.δ) z < 0

/-- An actual trajectory in the scaled time of the polynomial chart. -/
structure Passage (b : Block) (θ : Params) (h L : ℝ) (v z : ℝ → ℝ) : Prop where
  time : 0 < L
  start : v 0 = b.δ
  init : z 0 = h
  finish : v L = -b.δ
  inside : ∀ t ∈ Icc 0 L, (v t,z t) ∈ b.box
  horizontal : ∀ t ∈ Icc 0 L, HasDerivWithinAt v (-D θ (v t) (z t)) (Icc 0 L) t
  vertical : ∀ t ∈ Icc 0 L, HasDerivWithinAt z (-z t*G θ (v t) (z t)) (Icc 0 L) t

def Through (b : Block) (θ : Params) (h : ℝ) :=
  h ∈ Ioc 0 b.top ∧ ∃ L v z, Passage b θ h L v z


variable {b : Block} {θ : Params}

lemma center_good (b : Block) : Good b center := by
  have hp := b.δpos
  have hs := b.small
  have hu : 2*b.top ≤ b.δ := by
    unfold Block.top
    nlinarith [b.κsmall]
  have hv : ∀ v ∈ b.span, v^2 ≤ b.δ^2 := by
    intro v hv
    exact sq_le_sq.mpr ((abs_le.mpr hv).trans (le_abs_self _))
  constructor
  · simpa [M,center] using pow_pos hp 3
  · intro v hv'
    have h := hv v hv'
    have h₁ : |v| ≤ b.δ := abs_le.mpr hv'
    simp [M,ell,center]
    constructor
    · nlinarith [hv'.2]
    · calc
        |v|^3 ≤ b.δ^3 := by gcongr
        _ ≤ b.δ^2 := by nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg b.δ)]
        _ < b.top/8 := by nlinarith [b.width]
  · intro v hv' z hz
    have h : |v*z| ≤ b.δ*b.δ := by
      rw [abs_mul,abs_of_nonneg hz.1]
      exact mul_le_mul (abs_le.mpr hv') (hz.2.trans hu) hz.1 hp.le
    simp [Gv,G,R,S,center]
    refine ⟨?_,abs_lt.mpr ⟨?_,?_⟩⟩ <;>
      nlinarith [hv'.1,hv'.2,hz.1,(abs_le.mp h).1,(abs_le.mp h).2,hv v hv']
  · intro z hz
    simp [G,R,S,center]
    constructor <;> nlinarith [hz.1]

lemma good_near (b : Block) : ∀ᶠ θ in 𝓝 center, Good b θ := by
  have h := center_good b
  have hr := (show Continuous (fun θ => M θ b.δ) by unfold M; fun_prop).continuousAt
    |>.eventually (lt_mem_nhds h.right)
  have hh : ∀ᶠ θ in 𝓝 center, ∀ v ∈ b.span, 3/4 < ell θ v ∧ |M θ v| < b.top/8 := by
    refine compact_uniform isCompact_Icc fun v hv => ?_
    have he : Continuous (fun q : Params × ℝ => ell q.1 q.2) := by unfold ell; fun_prop
    have hm : Continuous (fun q : Params × ℝ => |M q.1 q.2|) := by unfold M; fun_prop
    have hl : 𝓝 center ×ˢ 𝓝[b.span] v ≤ 𝓝 (center,v) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mono le_rfl nhdsWithin_le_nhds
    exact ((he.continuousAt.tendsto.mono_left hl).eventually_const_lt (h.high v hv).1).and
      ((hm.continuousAt.tendsto.mono_left hl).eventually_lt_const (h.high v hv).2)
  have hs : ∀ᶠ θ in 𝓝 center, ∀ p ∈ b.box,
      0 < Gv θ p.1 p.2 ∧ |G θ p.1 p.2| < 4*b.δ := by
    refine compact_uniform b.box_compact fun p hp => ?_
    have he : Continuous (fun q : Params × Plane => Gv q.1 q.2.1 q.2.2) := by unfold Gv; fun_prop
    have hm : Continuous (fun q : Params × Plane => |G q.1 q.2.1 q.2.2|) := by
      unfold G R S; fun_prop
    have hl : 𝓝 center ×ˢ 𝓝[b.box] p ≤ 𝓝 (center,p) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mono le_rfl nhdsWithin_le_nhds
    exact ((he.continuousAt.tendsto.mono_left hl).eventually_const_lt (h.sign _ hp.1 _ hp.2).1).and
      ((hm.continuousAt.tendsto.mono_left hl).eventually_lt_const (h.sign _ hp.1 _ hp.2).2)
  have hf : ∀ᶠ θ in 𝓝 center, ∀ z ∈ Icc 0 (2*b.top),
      0 < G θ b.δ z ∧ G θ (-b.δ) z < 0 := by
    refine compact_uniform isCompact_Icc fun z hz => ?_
    have he : Continuous (fun q : Params × ℝ => G q.1 b.δ q.2) := by unfold G R S; fun_prop
    have hm : Continuous (fun q : Params × ℝ => G q.1 (-b.δ) q.2) := by unfold G R S; fun_prop
    have hl : 𝓝 center ×ˢ 𝓝[Icc 0 (2*b.top)] z ≤ 𝓝 (center,z) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mono le_rfl nhdsWithin_le_nhds
    exact ((he.continuousAt.tendsto.mono_left hl).eventually_const_lt (h.faces _ hz).1).and
      ((hm.continuousAt.tendsto.mono_left hl).eventually_lt_const (h.faces _ hz).2)
  filter_upwards [hr,hh,hs,hf] with θ h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,fun v hv z hz => h₃ (v,z) ⟨hv,hz⟩,h₄⟩

lemma Good.ell_pos (g : Good b θ) {v : ℝ} (hv : v ∈ b.span) : 0 < ell θ v :=
  lt_trans (by norm_num) (g.high v hv).1

lemma Good.D_strict (g : Good b θ) {v : ℝ} (hv : v ∈ b.span) : StrictMono (D θ v) :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h (g.ell_pos hv)) _

lemma Good.D_band (g : Good b θ) {v z : ℝ} (hv : v ∈ b.span) (hz : b.top/2 ≤ z) :
    z/2 < D θ v z := by
  have hp : 0 < z := lt_of_lt_of_le (half_pos b.top_pos) hz
  unfold D
  nlinarith [(g.high v hv).1,(abs_lt.mp (g.high v hv).2).1]


end I41.Circuit
