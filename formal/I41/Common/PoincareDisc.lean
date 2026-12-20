/- From the author-owned CrossBHalf/PoincareDisc.lean. Provenance and file digest in REUSE.md. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section


noncomputable section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace I41

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Construct a `Vec3` from three real coordinates. -/
def vec3 (x y z : ℝ) : Vec3 := WithLp.toLp 2 ![x, y, z]

@[simp] lemma vec3_0 (x y z : ℝ) : vec3 x y z 0 = x := rfl
@[simp] lemma vec3_1 (x y z : ℝ) : vec3 x y z 1 = y := rfl
@[simp] lemma vec3_2 (x y z : ℝ) : vec3 x y z 2 = z := rfl

lemma vec3_eq_iff (u : Vec3) (x y z : ℝ) :
    u = vec3 x y z ↔ u 0 = x ∧ u 1 = y ∧ u 2 = z := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    ext i
    fin_cases i <;> assumption

lemma norm_vec3_sq (x y z : ℝ) : ‖vec3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2, Real.norm_eq_abs, sq_abs]

lemma norm_vec3 (x y z : ℝ) : ‖vec3 x y z‖ = Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
  rw [← norm_vec3_sq, Real.sqrt_sq (norm_nonneg _)]

@[simp] lemma vec3_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3 x₁ y₁ z₁ - vec3 x₂ y₂ z₂ = vec3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  ext i
  fin_cases i <;> simp

lemma norm_vec3_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ‖vec3 x₁ y₁ z₁ - vec3 x₂ y₂ z₂‖ =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2) := by
  rw [vec3_sub, norm_vec3]

lemma vec3_norm_sq (u : Vec3) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

lemma inner_vec3 (u v : Vec3) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

@[fun_prop]
lemma continuous_vec3 {α : Type*} [TopologicalSpace α] {f g h : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun a => vec3 (f a) (g a) (h a)) := by
  unfold vec3
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> assumption

/-- Closed upper hemisphere `S²_+ ⊆ ℝ³` serving as the Poincaré disc. -/
@[ext]
structure PoincareDisc where
  val : Vec3
  norm_eq : ‖val‖ = 1
  third_nonneg : 0 ≤ val 2

namespace PoincareDisc

lemma val_ne_zero (u : PoincareDisc) : u.val ≠ 0 := by
  intro h
  have := u.norm_eq
  rw [h, norm_zero] at this
  norm_num at this

lemma val_injective : Function.Injective PoincareDisc.val := by
  intro u v h
  ext1
  exact h

/-- Great-circle distance in radians on `PoincareDisc`. -/
def greatCircleDist (u v : PoincareDisc) : ℝ :=
  InnerProductGeometry.angle u.val v.val

lemma greatCircleDist_eq_arccos (u v : PoincareDisc) :
    greatCircleDist u v = Real.arccos ⟪u.val, v.val⟫ := by
  simp [greatCircleDist, InnerProductGeometry.angle, u.norm_eq, v.norm_eq]

lemma greatCircleDist_self (u : PoincareDisc) : greatCircleDist u u = 0 :=
  InnerProductGeometry.angle_self u.val_ne_zero

lemma greatCircleDist_comm (u v : PoincareDisc) :
    greatCircleDist u v = greatCircleDist v u :=
  InnerProductGeometry.angle_comm u.val v.val

lemma greatCircleDist_nonneg (u v : PoincareDisc) : 0 ≤ greatCircleDist u v :=
  InnerProductGeometry.angle_nonneg u.val v.val

lemma greatCircleDist_le_pi (u v : PoincareDisc) : greatCircleDist u v ≤ Real.pi :=
  InnerProductGeometry.angle_le_pi u.val v.val

lemma greatCircleDist_eq_zero_iff (u v : PoincareDisc) :
    greatCircleDist u v = 0 ↔ u = v := by
  constructor
  · intro h
    obtain ⟨_, r, hr_pos, hr_eq⟩ := InnerProductGeometry.angle_eq_zero_iff.1 h
    have hn : ‖v.val‖ = r * ‖u.val‖ := by
      rw [hr_eq, norm_smul, Real.norm_of_nonneg hr_pos.le]
    rw [u.norm_eq, v.norm_eq, mul_one] at hn
    ext1
    rw [hr_eq, ← hn, one_smul]
  · rintro rfl
    exact greatCircleDist_self u

/-- Spherical triangle inequality for great-circle distance. -/
lemma greatCircleDist_triangle (u v w : PoincareDisc) :
    greatCircleDist u w ≤ greatCircleDist u v + greatCircleDist v w := by
  set a := greatCircleDist u v
  set b := greatCircleDist v w
  set c := greatCircleDist u w
  have ha0 : 0 ≤ a := greatCircleDist_nonneg u v
  have hb0 : 0 ≤ b := greatCircleDist_nonneg v w
  have hc0 : 0 ≤ c := greatCircleDist_nonneg u w
  have hcpi : c ≤ Real.pi := greatCircleDist_le_pi u w
  rcases le_total Real.pi (a + b) with hpi | hlt
  · exact hcpi.trans hpi
  · rw [← Real.strictAntiOn_cos.le_iff_ge (Set.mem_Icc.2 ⟨add_nonneg ha0 hb0, hlt⟩)
      (Set.mem_Icc.2 ⟨hc0, hcpi⟩)]
    rw [Real.cos_add]
    have hca : Real.cos a = ⟪u.val, v.val⟫ := by
      simpa [a, greatCircleDist, u.norm_eq, v.norm_eq] using
        InnerProductGeometry.cos_angle u.val v.val
    have hcb : Real.cos b = ⟪v.val, w.val⟫ := by
      simpa [b, greatCircleDist, v.norm_eq, w.norm_eq] using
        InnerProductGeometry.cos_angle v.val w.val
    have hcc : Real.cos c = ⟪u.val, w.val⟫ := by
      simpa [c, greatCircleDist, u.norm_eq, w.norm_eq] using
        InnerProductGeometry.cos_angle u.val w.val
    have hsa : 0 ≤ Real.sin a := InnerProductGeometry.sin_angle_nonneg u.val v.val
    have hsb : 0 ≤ Real.sin b := InnerProductGeometry.sin_angle_nonneg v.val w.val
    set u_perp := u.val - ⟪u.val, v.val⟫ • v.val
    set w_perp := w.val - ⟪w.val, v.val⟫ • v.val
    have huv : ⟪u.val, v.val⟫ = Real.cos a := hca.symm
    have hvu : ⟪v.val, u.val⟫ = Real.cos a := (real_inner_comm _ _).trans hca.symm
    have hvw : ⟪v.val, w.val⟫ = Real.cos b := hcb.symm
    have hwv : ⟪w.val, v.val⟫ = Real.cos b := (real_inner_comm _ _).trans hcb.symm
    have huw : ⟪u.val, w.val⟫ = Real.cos c := hcc.symm
    have hu_sq : ‖u_perp‖ ^ 2 = Real.sin a ^ 2 := by
      have hvv : ⟪v.val, v.val⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, v.norm_eq, one_pow]
      have huu : ⟪u.val, u.val⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, u.norm_eq, one_pow]
      rw [← real_inner_self_eq_norm_sq]
      simp only [u_perp, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, hvv, huu, huv, hvu]
      nlinarith [Real.sin_sq_add_cos_sq a]
    have hw_sq : ‖w_perp‖ ^ 2 = Real.sin b ^ 2 := by
      have hvv : ⟪v.val, v.val⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, v.norm_eq, one_pow]
      have hww : ⟪w.val, w.val⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, w.norm_eq, one_pow]
      rw [← real_inner_self_eq_norm_sq]
      simp only [w_perp, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, hvv, hww, hvw, hwv]
      nlinarith [Real.sin_sq_add_cos_sq b]
    have hu_norm : ‖u_perp‖ = Real.sin a := by
      have h1 := congrArg Real.sqrt hu_sq
      simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hsa] using h1
    have hw_norm : ‖w_perp‖ = Real.sin b := by
      have h1 := congrArg Real.sqrt hw_sq
      simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hsb] using h1
    have hcs : |⟪u_perp, w_perp⟫| ≤ Real.sin a * Real.sin b := by
      rw [← hu_norm, ← hw_norm]
      exact abs_real_inner_le_norm u_perp w_perp
    have hinner : ⟪u_perp, w_perp⟫ = Real.cos c - Real.cos a * Real.cos b := by
      have hvv : ⟪v.val, v.val⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, v.norm_eq, one_pow]
      simp only [u_perp, w_perp, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, hvv, huv, hvw, hwv, huw]
      ring
    rw [hinner] at hcs
    linarith [(abs_le.1 hcs).1]

/-- Chord-length identity `‖u.val - v.val‖ = 2 * sin (greatCircleDist u v / 2)`. -/
lemma norm_sub_eq_two_sin_half (u v : PoincareDisc) :
    ‖u.val - v.val‖ = 2 * Real.sin (greatCircleDist u v / 2) := by
  set θ := greatCircleDist u v
  have hθ0 : 0 ≤ θ := greatCircleDist_nonneg u v
  have hθpi : θ ≤ Real.pi := greatCircleDist_le_pi u v
  have hsin_nn : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hcos : Real.cos θ = ⟪u.val, v.val⟫ := by
    simpa [θ, greatCircleDist, u.norm_eq, v.norm_eq] using
      InnerProductGeometry.cos_angle u.val v.val
  have hsq : ‖u.val - v.val‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    have huu : ⟪u.val, u.val⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, u.norm_eq, one_pow]
    have hvv : ⟪v.val, v.val⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, v.norm_eq, one_pow]
    have huv : ⟪u.val, v.val⟫ = Real.cos θ := hcos.symm
    have hvu : ⟪v.val, u.val⟫ = Real.cos θ := (real_inner_comm _ _).trans hcos.symm
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, huu, hvv, huv, hvu]
    have hcos_double : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      rw [mul_div_cancel₀ _ (by norm_num)] at h
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    linarith
  have h1 := congrArg Real.sqrt hsq
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sin (θ / 2))] using h1

/-- Chord length is bounded above by great-circle distance. -/
lemma norm_sub_le_greatCircleDist (u v : PoincareDisc) :
    ‖u.val - v.val‖ ≤ greatCircleDist u v := by
  rw [norm_sub_eq_two_sin_half]
  set θ := greatCircleDist u v
  rcases eq_or_lt_of_le (greatCircleDist_nonneg u v) with h0 | hpos
  · have hθ0 : θ = 0 := h0.symm
    rw [hθ0]; simp
  · have hsin := Real.sin_lt (half_pos hpos)
    linarith

/-- Great-circle distance is at most `π / 2` times chord length. -/
lemma greatCircleDist_le_pi_div_two_mul_norm_sub (u v : PoincareDisc) :
    greatCircleDist u v ≤ (Real.pi / 2) * ‖u.val - v.val‖ := by
  rw [norm_sub_eq_two_sin_half]
  set θ := greatCircleDist u v
  have hθ0 : 0 ≤ θ := greatCircleDist_nonneg u v
  have hθpi : θ ≤ Real.pi := greatCircleDist_le_pi u v
  have hsin := Real.mul_le_sin (by linarith) (by linarith : θ / 2 ≤ Real.pi / 2)
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2 : (2 / Real.pi) * θ ≤ 2 * Real.sin (θ / 2) := by linarith
  calc θ = (Real.pi / 2) * ((2 / Real.pi) * θ) := by field_simp [hpi.ne']
    _ ≤ (Real.pi / 2) * (2 * Real.sin (θ / 2)) := mul_le_mul_of_nonneg_left h2 (by positivity)

instance : MetricSpace PoincareDisc where
  dist := greatCircleDist
  dist_self := greatCircleDist_self
  dist_comm := greatCircleDist_comm
  dist_triangle := greatCircleDist_triangle
  eq_of_dist_eq_zero := fun h => (greatCircleDist_eq_zero_iff _ _).1 h

lemma dist_eq (u v : PoincareDisc) : dist u v = greatCircleDist u v := rfl

lemma dist_eq_arccos (u v : PoincareDisc) : dist u v = Real.arccos ⟪u.val, v.val⟫ :=
  greatCircleDist_eq_arccos u v

lemma norm_sub_le_dist (u v : PoincareDisc) : ‖u.val - v.val‖ ≤ dist u v :=
  norm_sub_le_greatCircleDist u v

lemma dist_le_pi_div_two_mul_norm_sub (u v : PoincareDisc) :
    dist u v ≤ (Real.pi / 2) * ‖u.val - v.val‖ :=
  greatCircleDist_le_pi_div_two_mul_norm_sub u v

lemma continuous_val : Continuous PoincareDisc.val := by
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε, hε, fun v hv => ?_⟩
  exact (norm_sub_le_dist v u).trans_lt (by simpa [dist_eq_norm] using hv)

/-- Subtype of the unit upper hemisphere in `Vec3` with the Euclidean subspace topology. -/
abbrev SphereSub := { u : Vec3 // ‖u‖ = 1 ∧ 0 ≤ u 2 }

/-- Homeomorphism between `PoincareDisc` (great-circle metric) and the Euclidean subspace `S²_+`. -/
def toSphereSubHomeomorph : PoincareDisc ≃ₜ SphereSub where
  toFun u := ⟨u.val, u.norm_eq, u.third_nonneg⟩
  invFun u := ⟨u.1, u.2.1, u.2.2⟩
  left_inv u := by cases u; rfl
  right_inv u := by cases u; rfl
  continuous_toFun := continuous_val.subtype_mk _
  continuous_invFun := by
    rw [Metric.continuous_iff]
    intro u ε hε
    refine ⟨ε / (Real.pi / 2), div_pos hε (by positivity), fun v hv => ?_⟩
    have h1 : dist (⟨v.1, v.2.1, v.2.2⟩ : PoincareDisc) ⟨u.1, u.2.1, u.2.2⟩ ≤
        (Real.pi / 2) * ‖v.1 - u.1‖ := dist_le_pi_div_two_mul_norm_sub _ _
    have h2 : ‖v.1 - u.1‖ < ε / (Real.pi / 2) := by
      simpa [Subtype.dist_eq, dist_eq_norm] using hv
    calc dist (⟨v.1, v.2.1, v.2.2⟩ : PoincareDisc) ⟨u.1, u.2.1, u.2.2⟩
        ≤ (Real.pi / 2) * ‖v.1 - u.1‖ := h1
      _ < (Real.pi / 2) * (ε / (Real.pi / 2)) :=
          mul_lt_mul_of_pos_left h2 (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)

instance : CompactSpace PoincareDisc := by
  let S : Set Vec3 := { u : Vec3 | ‖u‖ = 1 ∧ 0 ≤ u 2 }
  have hS_closed : IsClosed S :=
    (isClosed_eq continuous_norm continuous_const).inter
      (isClosed_le continuous_const ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)))
  have hS_bounded : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Vec3)]
    refine ⟨1, fun u hu => ?_⟩
    simpa [mem_closedBall_zero_iff] using hu.1.le
  have hS_compact : IsCompact S :=
    Metric.isCompact_of_isClosed_isBounded hS_closed hS_bounded
  have : CompactSpace SphereSub := isCompact_iff_compactSpace.1 hS_compact
  exact toSphereSubHomeomorph.symm.compactSpace

end PoincareDisc

/-- Poincaré embedding `(x, y) ↦ (x, y, 1) / √(1 + x² + y²)`. -/
def poincareEmbed (z : ℝ × ℝ) : PoincareDisc :=
  let r := Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2)
  { val := vec3 (z.1 / r) (z.2 / r) (1 / r)
    norm_eq := by
      have hr : r ^ 2 = 1 + z.1 ^ 2 + z.2 ^ 2 := Real.sq_sqrt (by positivity)
      have hr0 : r ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
      rw [norm_vec3]
      rw [show (z.1 / r) ^ 2 + (z.2 / r) ^ 2 + (1 / r) ^ 2 = 1 by
        field_simp [hr0]; nlinarith]
      exact Real.sqrt_one
    third_nonneg := by
      change 0 ≤ 1 / Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2)
      positivity }

lemma poincareEmbed_val_2_pos (z : ℝ × ℝ) : 0 < (poincareEmbed z).val 2 := by
  change 0 < 1 / Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2)
  positivity

lemma poincareEmbed_injective : Function.Injective poincareEmbed := by
  intro z₁ z₂ h
  have h2_1 : (poincareEmbed z₁).val 2 ≠ 0 := (poincareEmbed_val_2_pos z₁).ne'
  have h2_2 : (poincareEmbed z₂).val 2 ≠ 0 := (poincareEmbed_val_2_pos z₂).ne'
  have h0 := congrArg (fun u : PoincareDisc => u.val 0 / u.val 2) h
  have h1 := congrArg (fun u : PoincareDisc => u.val 1 / u.val 2) h
  simp only [poincareEmbed, vec3_0, vec3_1, vec3_2] at h0 h1
  have hr1 : Real.sqrt (1 + z₁.1 ^ 2 + z₁.2 ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have hr2 : Real.sqrt (1 + z₂.1 ^ 2 + z₂.2 ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  field_simp [hr1, hr2] at h0 h1
  exact Prod.ext h0 h1

@[fun_prop]
lemma continuous_poincareEmbed : Continuous poincareEmbed := by
  have hsub : Continuous (fun z : ℝ × ℝ =>
      (⟨vec3 (z.1 / Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2))
             (z.2 / Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2))
             (1 / Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2)),
        (poincareEmbed z).norm_eq, (poincareEmbed z).third_nonneg⟩ : PoincareDisc.SphereSub)) := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_vec3 ?_ ?_ ?_ <;>
      exact Continuous.div (by fun_prop) (by fun_prop) fun z => ne_of_gt (Real.sqrt_pos.2 (by positivity))
  exact PoincareDisc.toSphereSubHomeomorph.symm.continuous.comp hsub

/-- North pole `N = (0, 1, 0)` on the Poincaré equator. -/
def northPole : PoincareDisc where
  val := vec3 0 1 0
  norm_eq := by rw [norm_vec3]; norm_num
  third_nonneg := by simp

/-- Normalization of a nonzero `Vec3` with nonnegative third coordinate into `PoincareDisc`. -/
def normalizeDisc (w : Vec3) (hw : w ≠ 0) (hw2 : 0 ≤ w 2) : PoincareDisc where
  val := (‖w‖)⁻¹ • w
  norm_eq := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  third_nonneg := by
    change (‖w‖)⁻¹ * w 2 ≥ 0
    exact mul_nonneg (inv_nonneg.2 (norm_nonneg w)) hw2

lemma normalizeDisc_smul_pos {w : Vec3} (hw : w ≠ 0) (hw2 : 0 ≤ w 2) {c : ℝ} (hc : 0 < c)
    (hcw : c • w ≠ 0) (hcw2 : 0 ≤ (c • w) 2) :
    normalizeDisc (c • w) hcw hcw2 = normalizeDisc w hw hw2 := by
  ext1
  change (‖c • w‖)⁻¹ • (c • w) = (‖w‖)⁻¹ • w
  rw [norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul]
  congr 1
  field_simp [hc.ne']

lemma normalizeDisc_poincareEmbed_pre {x y r : ℝ} (hr : 0 < r)
    (hw : vec3 (x / r) (y / r) (1 / r) ≠ 0) (hw2 : 0 ≤ (vec3 (x / r) (y / r) (1 / r)) 2) :
    normalizeDisc (vec3 (x / r) (y / r) (1 / r)) hw hw2 = poincareEmbed (x, y) := by
  have heq : vec3 (x / r) (y / r) (1 / r) = r⁻¹ • vec3 x y 1 := by
    ext i; fin_cases i <;> simp [vec3, div_eq_inv_mul]
  have h1 : vec3 x y 1 ≠ 0 := by
    intro h0
    have := congrArg (fun v : Vec3 => v 2) h0
    simp at this
  have h2 : 0 ≤ (vec3 x y 1) 2 := by simp
  have hnorm : normalizeDisc (r⁻¹ • vec3 x y 1) (by rwa [← heq]) (by rwa [← heq]) =
      normalizeDisc (vec3 x y 1) h1 h2 :=
    normalizeDisc_smul_pos h1 h2 (inv_pos.2 hr) _ _
  have hconv : normalizeDisc (vec3 (x / r) (y / r) (1 / r)) hw hw2 =
      normalizeDisc (vec3 x y 1) h1 h2 := by
    have : ∀ (a b : Vec3) (ha : a ≠ 0) (ha2 : 0 ≤ a 2) (hb : b ≠ 0) (hb2 : 0 ≤ b 2),
        a = b → normalizeDisc a ha ha2 = normalizeDisc b hb hb2 := by
      rintro a _ ha ha2 hb hb2 rfl; rfl
    exact (this _ _ hw hw2 _ _ heq).trans hnorm
  rw [hconv]
  ext1
  change (‖vec3 x y 1‖)⁻¹ • vec3 x y 1 = _
  have hn : ‖vec3 x y 1‖ = Real.sqrt (1 + x ^ 2 + y ^ 2) := by
    rw [norm_vec3]; congr 1; ring
  rw [hn]
  ext i; fin_cases i <;> simp [poincareEmbed, div_eq_inv_mul]

lemma dist_normalizeDisc_le {u : PoincareDisc} {w : Vec3} (hw : w ≠ 0) (hw2 : 0 ≤ w 2) :
    dist u (normalizeDisc w hw hw2) ≤ Real.pi * ‖w - u.val‖ := by
  have hnorm_diff : |‖w‖ - 1| ≤ ‖w - u.val‖ := by
    simpa [u.norm_eq] using abs_norm_sub_norm_le w u.val
  have hval_diff : ‖u.val - (‖w‖)⁻¹ • w‖ ≤ 2 * ‖w - u.val‖ := by
    have heq : u.val - (‖w‖)⁻¹ • w = (u.val - w) + (1 - (‖w‖)⁻¹) • w := by
      rw [sub_smul, one_smul]; abel
    have hnorm_sec : ‖(1 - (‖w‖)⁻¹) • w‖ = |‖w‖ - 1| := by
      rw [norm_smul, Real.norm_eq_abs]
      have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
      calc |1 - (‖w‖)⁻¹| * ‖w‖ = |(1 - (‖w‖)⁻¹) * ‖w‖| := by
            rw [abs_mul, abs_of_pos hw0]
        _ = |‖w‖ - 1| := by
            congr 1; field_simp [hw0.ne']
    calc ‖u.val - (‖w‖)⁻¹ • w‖
        ≤ ‖u.val - w‖ + ‖(1 - (‖w‖)⁻¹) • w‖ := by rw [heq]; exact norm_add_le _ _
      _ = ‖w - u.val‖ + |‖w‖ - 1| := by rw [norm_sub_rev, hnorm_sec]
      _ ≤ 2 * ‖w - u.val‖ := by linarith
  calc dist u (normalizeDisc w hw hw2)
      ≤ (Real.pi / 2) * ‖u.val - (normalizeDisc w hw hw2).val‖ :=
        PoincareDisc.dist_le_pi_div_two_mul_norm_sub _ _
    _ ≤ (Real.pi / 2) * (2 * ‖w - u.val‖) :=
        mul_le_mul_of_nonneg_left hval_diff (by positivity)
    _ = Real.pi * ‖w - u.val‖ := by ring
/-- Unnormalized vector produced by the homogenized planar affine action. -/
def poincareActionVec (A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)) (u : PoincareDisc) : Vec3 :=
  let v := A.linear (u.val 0, u.val 1) + u.val 2 • A (0, 0)
  vec3 v.1 v.2 (u.val 2)

lemma poincareActionVec_ne_zero (A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)) (u : PoincareDisc) :
    poincareActionVec A u ≠ 0 := by
  intro h0
  have h2 : u.val 2 = 0 := by simpa [poincareActionVec] using congrArg (fun z : Vec3 => z 2) h0
  have h01 : A.linear (u.val 0, u.val 1) + u.val 2 • A (0, 0) = (0, 0) := by
    ext
    · simpa [poincareActionVec] using congrArg (fun z : Vec3 => z 0) h0
    · simpa [poincareActionVec] using congrArg (fun z : Vec3 => z 1) h0
  have hv_lin : A.linear (u.val 0, u.val 1) = (0, 0) := by
    simpa [h2] using h01
  have hu01 : (u.val 0, u.val 1) = ((0 : ℝ), (0 : ℝ)) :=
    A.linear.injective (hv_lin.trans (map_zero A.linear).symm)
  have hu0 : u.val 0 = 0 := congrArg Prod.fst hu01
  have hu1 : u.val 1 = 0 := congrArg Prod.snd hu01
  have hn := vec3_norm_sq u.val
  rw [u.norm_eq, hu0, hu1, h2] at hn
  norm_num at hn

lemma poincareActionVec_third_nonneg (A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)) (u : PoincareDisc) :
    0 ≤ (poincareActionVec A u) 2 := by
  simpa [poincareActionVec] using u.third_nonneg

/-- Homogenized action of a planar affine equivalence on the Poincaré hemisphere. -/
def poincareAction (A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)) (u : PoincareDisc) : PoincareDisc :=
  normalizeDisc (poincareActionVec A u)
    (poincareActionVec_ne_zero A u) (poincareActionVec_third_nonneg A u)

lemma poincareAction_poincareEmbed (A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)) (p : ℝ × ℝ) :
    poincareAction A (poincareEmbed p) = poincareEmbed (A p) := by
  set r := Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hAp : A p = A.linear p + A (0, 0) := by
    have h0p : ((0 : ℝ), (0 : ℝ)) + p = p := zero_add p
    conv_lhs => rw [← h0p, add_comm, ← vadd_eq_add, AffineEquiv.map_vadd, vadd_eq_add]
  have hv : A.linear ((poincareEmbed p).val 0, (poincareEmbed p).val 1) +
      (poincareEmbed p).val 2 • A (0, 0) = r⁻¹ • A p := by
    have hpt : ((poincareEmbed p).val 0, (poincareEmbed p).val 1) = r⁻¹ • p := by
      ext <;> simp [poincareEmbed, r, div_eq_inv_mul]
    have hz : (poincareEmbed p).val 2 = r⁻¹ := by
      simp [poincareEmbed, r, div_eq_inv_mul]
    rw [hpt, hz, map_smul, ← smul_add, ← hAp]
  have heq : poincareActionVec A (poincareEmbed p) =
      vec3 ((A p).1 / r) ((A p).2 / r) (1 / r) := by
    have hpt2 : (poincareEmbed p).val 2 = 1 / r := rfl
    have hveq : poincareActionVec A (poincareEmbed p) =
        vec3 (r⁻¹ • A p).1 (r⁻¹ • A p).2 ((poincareEmbed p).val 2) := by
      change vec3 (A.linear ((poincareEmbed p).val 0, (poincareEmbed p).val 1) +
            (poincareEmbed p).val 2 • A (0, 0)).1
          (A.linear ((poincareEmbed p).val 0, (poincareEmbed p).val 1) +
            (poincareEmbed p).val 2 • A (0, 0)).2
          ((poincareEmbed p).val 2) = _
      rw [hv]
    rw [hveq, hpt2]
    ext i; fin_cases i <;> simp [div_eq_inv_mul]
  have hcon : ∀ (a b : Vec3) (ha : a ≠ 0) (ha2 : 0 ≤ a 2) (hb : b ≠ 0) (hb2 : 0 ≤ b 2),
      a = b → normalizeDisc a ha ha2 = normalizeDisc b hb hb2 := by
    rintro a _ ha ha2 hb hb2 rfl; rfl
  refine (hcon _ _ _ _ (by
    intro h0
    have := congrArg (fun z : Vec3 => z 2) h0
    simp at this; exact hr.ne' this) (by simp; positivity) heq).trans ?_
  exact normalizeDisc_poincareEmbed_pre hr _ _

lemma tendsto_poincareAction_uniform {α : Type*} {F : Filter α}
    {A : α → AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)}
    (h0 : Tendsto (fun a => A a (0, 0)) F (𝓝 (0, 0)))
    (h1 : Tendsto (fun a => (A a).linear (1, 0)) F (𝓝 (1, 0)))
    (h2 : Tendsto (fun a => (A a).linear (0, 1)) F (𝓝 (0, 1))) :
    ∀ ε > 0, ∀ᶠ a in F, ∀ u : PoincareDisc, dist (poincareAction (A a) u) u < ε := by
  intro ε hε
  set δ := ε / (8 * Real.pi)
  have hδ : 0 < δ := by positivity
  have h0b := h0.eventually (Metric.ball_mem_nhds (0, 0) hδ)
  have h1b := h1.eventually (Metric.ball_mem_nhds (1, 0) hδ)
  have h2b := h2.eventually (Metric.ball_mem_nhds (0, 1) hδ)
  filter_upwards [h0b, h1b, h2b] with a ha0 ha1 ha2 u
  have h0_1 : |(A a (0, 0)).1| < δ := by
    simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using (lt_of_le_of_lt (le_max_left _ _) ha0)
  have h0_2 : |(A a (0, 0)).2| < δ := by
    simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using (lt_of_le_of_lt (le_max_right _ _) ha0)
  have h1_1 : |((A a).linear (1, 0)).1 - 1| < δ := by
    simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using (lt_of_le_of_lt (le_max_left _ _) ha1)
  have h1_2 : |((A a).linear (1, 0)).2| < δ := by
    simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using (lt_of_le_of_lt (le_max_right _ _) ha1)
  have h2_1 : |((A a).linear (0, 1)).1| < δ := by
    simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using (lt_of_le_of_lt (le_max_left _ _) ha2)
  have h2_2 : |((A a).linear (0, 1)).2 - 1| < δ := by
    simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using (lt_of_le_of_lt (le_max_right _ _) ha2)
  have hu0 : |u.val 0| ≤ 1 := by
    have hn := vec3_norm_sq u.val
    rw [u.norm_eq, one_pow] at hn
    have hsq : |u.val 0| ^ 2 ≤ 1 := by
      rw [sq_abs]; linarith [sq_nonneg (u.val 1), sq_nonneg (u.val 2)]
    nlinarith [abs_nonneg (u.val 0)]
  have hu1 : |u.val 1| ≤ 1 := by
    have hn := vec3_norm_sq u.val
    rw [u.norm_eq, one_pow] at hn
    have hsq : |u.val 1| ^ 2 ≤ 1 := by
      rw [sq_abs]; linarith [sq_nonneg (u.val 0), sq_nonneg (u.val 2)]
    nlinarith [abs_nonneg (u.val 1)]
  have hu2 : |u.val 2| ≤ 1 := by
    have hn := vec3_norm_sq u.val
    rw [u.norm_eq, one_pow] at hn
    have hsq : |u.val 2| ^ 2 ≤ 1 := by
      rw [sq_abs]; linarith [sq_nonneg (u.val 0), sq_nonneg (u.val 1)]
    nlinarith [abs_nonneg (u.val 2)]
  let v := (A a).linear (u.val 0, u.val 1) + u.val 2 • A a (0, 0)
  have hv_lin : (A a).linear (u.val 0, u.val 1) =
      u.val 0 • (A a).linear (1, 0) + u.val 1 • (A a).linear (0, 1) := by
    have hdec : (u.val 0, u.val 1) = u.val 0 • ((1 : ℝ), (0 : ℝ)) + u.val 1 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hdec, map_add, map_smul, map_smul]
  have hv1_diff : |v.1 - u.val 0| < 3 * δ := by
    have heq : v.1 - u.val 0 =
        u.val 0 * (((A a).linear (1, 0)).1 - 1) +
        u.val 1 * ((A a).linear (0, 1)).1 +
        u.val 2 * (A a (0, 0)).1 := by
      dsimp [v]; rw [hv_lin]; simp; ring
    have htri1 : |u.val 0 * (((A a).linear (1, 0)).1 - 1) +
          u.val 1 * ((A a).linear (0, 1)).1 + u.val 2 * (A a (0, 0)).1| ≤
        |u.val 0 * (((A a).linear (1, 0)).1 - 1)| +
          |u.val 1 * ((A a).linear (0, 1)).1| + |u.val 2 * (A a (0, 0)).1| := by
      have h12 := abs_add_le (u.val 0 * (((A a).linear (1, 0)).1 - 1))
        (u.val 1 * ((A a).linear (0, 1)).1)
      have h123 := abs_add_le (u.val 0 * (((A a).linear (1, 0)).1 - 1) +
        u.val 1 * ((A a).linear (0, 1)).1) (u.val 2 * (A a (0, 0)).1)
      linarith
    have ha1' : |u.val 0| * |((A a).linear (1, 0)).1 - 1| < δ := by
      nlinarith [abs_nonneg (u.val 0), abs_nonneg (((A a).linear (1, 0)).1 - 1)]
    have ha2' : |u.val 1| * |((A a).linear (0, 1)).1| < δ := by
      nlinarith [abs_nonneg (u.val 1), abs_nonneg (((A a).linear (0, 1)).1)]
    have ha3' : |u.val 2| * |(A a (0, 0)).1| < δ := by
      nlinarith [abs_nonneg (u.val 2), abs_nonneg ((A a (0, 0)).1)]
    rw [heq]
    simp only [abs_mul] at htri1
    linarith
  have hv2_diff : |v.2 - u.val 1| < 3 * δ := by
    have heq : v.2 - u.val 1 =
        u.val 0 * ((A a).linear (1, 0)).2 +
        u.val 1 * (((A a).linear (0, 1)).2 - 1) +
        u.val 2 * (A a (0, 0)).2 := by
      dsimp [v]; rw [hv_lin]; simp; ring
    have htri1 : |u.val 0 * ((A a).linear (1, 0)).2 +
          u.val 1 * (((A a).linear (0, 1)).2 - 1) + u.val 2 * (A a (0, 0)).2| ≤
        |u.val 0 * ((A a).linear (1, 0)).2| +
          |u.val 1 * (((A a).linear (0, 1)).2 - 1)| + |u.val 2 * (A a (0, 0)).2| := by
      have h12 := abs_add_le (u.val 0 * ((A a).linear (1, 0)).2)
        (u.val 1 * (((A a).linear (0, 1)).2 - 1))
      have h123 := abs_add_le (u.val 0 * ((A a).linear (1, 0)).2 +
        u.val 1 * (((A a).linear (0, 1)).2 - 1)) (u.val 2 * (A a (0, 0)).2)
      linarith
    have ha1' : |u.val 0| * |((A a).linear (1, 0)).2| < δ := by
      nlinarith [abs_nonneg (u.val 0), abs_nonneg (((A a).linear (1, 0)).2)]
    have ha2' : |u.val 1| * |((A a).linear (0, 1)).2 - 1| < δ := by
      nlinarith [abs_nonneg (u.val 1), abs_nonneg (((A a).linear (0, 1)).2 - 1)]
    have ha3' : |u.val 2| * |(A a (0, 0)).2| < δ := by
      nlinarith [abs_nonneg (u.val 2), abs_nonneg ((A a (0, 0)).2)]
    rw [heq]
    simp only [abs_mul] at htri1
    linarith
  let w := poincareActionVec (A a) u
  have hw_diff : ‖w - u.val‖ ≤ 6 * δ := by
    rw [← Real.sqrt_sq (norm_nonneg _), vec3_norm_sq]
    change Real.sqrt ((v.1 - u.val 0) ^ 2 + (v.2 - u.val 1) ^ 2 + (u.val 2 - u.val 2) ^ 2) ≤ 6 * δ
    rw [sub_self, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    have hsum : (v.1 - u.val 0) ^ 2 + (v.2 - u.val 1) ^ 2 ≤ (6 * δ) ^ 2 := by
      have h1 : (v.1 - u.val 0) ^ 2 ≤ (3 * δ) ^ 2 := by
        rw [← sq_abs (v.1 - u.val 0)]; exact sq_le_sq' (by linarith [abs_nonneg (v.1 - u.val 0)]) hv1_diff.le
      have h2 : (v.2 - u.val 1) ^ 2 ≤ (3 * δ) ^ 2 := by
        rw [← sq_abs (v.2 - u.val 1)]; exact sq_le_sq' (by linarith [abs_nonneg (v.2 - u.val 1)]) hv2_diff.le
      nlinarith
    exact (Real.sqrt_le_iff).2 ⟨by positivity, hsum⟩
  rw [dist_comm]
  calc dist u (poincareAction (A a) u)
      ≤ Real.pi * ‖w - u.val‖ := dist_normalizeDisc_le _ _
    _ ≤ Real.pi * (6 * δ) := mul_le_mul_of_nonneg_left hw_diff Real.pi_pos.le
    _ < ε := by
        have : Real.pi * (6 * (ε / (8 * Real.pi))) = 3 * ε / 4 := by
          field_simp [Real.pi_pos.ne']; ring
        dsimp [δ] at *; linarith


end I41
