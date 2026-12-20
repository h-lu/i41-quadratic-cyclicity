module

public import I41.Problem
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

/-!
An independent localization by three points. A small reverse Hausdorff
neighbourhood forces a common point of *all* convex supersets of an orbit.
This part is independent of the field and of the external one-nest proof.
-/
noncomputable section
open Set Metric Filter Topology
namespace I41

def project (u : PoincareDisc) : Plane := (u.val 0 / u.val 2, u.val 1 / u.val 2)

lemma continuous_coord (i : Fin 3) : Continuous (fun u : PoincareDisc => u.val i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp PoincareDisc.continuous_val

lemma project_continuousAt {p : PoincareDisc} (hp : p.val 2 ≠ 0) : ContinuousAt project p :=
  ((continuous_coord 0).continuousAt.div (continuous_coord 2).continuousAt hp).prodMk_nhds
    ((continuous_coord 1).continuousAt.div (continuous_coord 2).continuousAt hp)

@[simp] lemma project_embed (p : Plane) : project (poincareEmbed p) = p := by
  have hr : 0 < Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2) := Real.sqrt_pos.2 (by positivity)
  ext <;> simp only [project, poincareEmbed, vec3_0, vec3_1, vec3_2] <;> field_simp

/-- The centroid of the points of the marked parabola at x = -1, 0, 1. -/
def center : Plane := (0, -1/3)

def area (a b : Plane) : ℝ := det2 (a - center) (b - center)

lemma continuous_area : Continuous (fun p : Plane × Plane => area p.1 p.2) := by
  unfold area det2
  fun_prop

lemma triangle_mem {a b c : Plane} {K : Set Plane}
    (hK : Convex ℝ K) (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (hab : 0 < area a b) (hbc : 0 < area b c) (hca : 0 < area c a) :
    center ∈ K := by
  let w : Fin 3 → ℝ := ![area b c, area c a, area a b]
  let z : Fin 3 → Plane := ![a, b, c]
  have hw : ∀ i ∈ Finset.univ, 0 ≤ w i := by
    intro i _
    fin_cases i
    · exact hbc.le
    · exact hca.le
    · exact hab.le
  have hz : ∀ i ∈ Finset.univ, z i ∈ K := by
    intro i _
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have hp : 0 < area b c + area c a + area a b := by positivity
  have hsum : 0 < ∑ i, w i := by simpa [Fin.sum_univ_three, w] using hp
  have h := hK.centerMass_mem hw hsum hz
  have he : Finset.univ.centerMass w z = center := by
    simp only [Finset.centerMass, Fin.sum_univ_three]
    change (area b c + area c a + area a b)⁻¹ •
      (area b c • a + area c a • b + area a b • c) = center
    rw [inv_smul_eq_iff₀ hp.ne']
    ext <;> simp only [area, det2, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  exact he ▸ h

lemma arc_area_signs :
    0 < area (project (arc (-1))) (project (arc 0)) ∧
    0 < area (project (arc 0)) (project (arc 1)) ∧
    0 < area (project (arc 1)) (project (arc (-1))) := by
  simp only [arc, project_embed, area, det2, center, parabola, Prod.fst_sub, Prod.snd_sub]
  constructor
  · nlinarith [lam_sq]
  constructor <;> nlinarith [lam_sq]

lemma stable_area_plane {a b : Plane} (h : 0 < area a b) :
    ∃ d > 0, ∀ u v, dist u a < d → dist v b < d → 0 < area u v := by
  have hh : ∀ᶠ p : Plane × Plane in 𝓝 (a,b), 0 < area p.1 p.2 :=
    (continuous_area.continuousAt (x := (a,b))).eventually (lt_mem_nhds h)
  obtain ⟨d,hd,hsmall⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨d,hd,fun u v hu hv => hsmall (y := (u,v)) ?_⟩
  rw [Prod.dist_eq]
  exact max_lt hu hv

lemma stable_area {a b : PoincareDisc}
    (hx : ContinuousAt project a) (hy : ContinuousAt project b)
    (h : 0 < area (project a) (project b)) :
    ∃ d > 0, ∀ u v : PoincareDisc, dist u a < d → dist v b < d →
        0 < area (project u) (project v) := by
  obtain ⟨d,hd,he⟩ := stable_area_plane h
  obtain ⟨e,he',h₁⟩ := Metric.continuousAt_iff.mp hx d hd
  obtain ⟨r,hr,h₂⟩ := Metric.continuousAt_iff.mp hy d hd
  exact ⟨min e r, lt_min he' hr, fun u v hu hv =>
    he _ _ (h₁ (lt_min_iff.mp hu).1) (h₂ (lt_min_iff.mp hv).2)⟩

lemma stable_pair {x y : ℝ} (h : 0 < area (project (arc x)) (project (arc y))) :
    ∃ d > 0, ∀ u v : PoincareDisc, dist u (arc x) < d → dist v (arc y) < d →
        0 < area (project u) (project v) :=
  stable_area (project_continuousAt (poincareEmbed_val_2_pos (x,parabola x)).ne')
    (project_continuousAt (poincareEmbed_val_2_pos (y,parabola y)).ne') h

theorem convex_capture :
    ∃ d > 0, ∀ F : QuadField, ∀ Γ ∈ counted F d,
      ∀ K : Set Plane, Convex ℝ K → Γ ⊆ K → center ∈ K := by
  obtain ⟨h₁,h₂,h₃⟩ := arc_area_signs
  obtain ⟨d₁,hd₁,g₁⟩ := stable_pair h₁
  obtain ⟨d₂,hd₂,g₂⟩ := stable_pair h₂
  obtain ⟨d₃,hd₃,g₃⟩ := stable_pair h₃
  refine ⟨min d₁ (min d₂ d₃), by positivity, ?_⟩
  intro F Γ hΓ K hK hs
  have reach := (hausdorff_inclusions hΓ.1.1 hΓ.2).2
  obtain ⟨a,ha,hda⟩ := reach _ (arc_mem (-1))
  obtain ⟨b,hb,hdb⟩ := reach _ (arc_mem 0)
  obtain ⟨c,hc,hdc⟩ := reach _ (arc_mem 1)
  simp only [lt_min_iff] at hda hdb hdc
  refine triangle_mem hK (hs ha) (hs hb) (hs hc) ?_ ?_ ?_
  · simpa only [project_embed] using g₁ _ _ hda.1 hdb.1
  · simpa only [project_embed] using g₂ _ _ hdb.2.1 hdc.2.1
  · simpa only [project_embed] using g₃ _ _ hdc.2.2 hda.2.2

end I41
