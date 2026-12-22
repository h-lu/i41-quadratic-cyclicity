/- From the author-owned CrossBHalf/PoincareDisc.lean. Provenance and file digest in REUSE.md. -/
module

public import I41.PalomarDefinitions

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section


noncomputable section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace I41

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
