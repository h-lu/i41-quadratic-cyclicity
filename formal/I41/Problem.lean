module

public import I41.Common.Poincare
public import I41.Common.PoincareDisc
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
The public 40-page version, equations (1.1)–(1.3) and Theorem 1.1.
Every orbit here is a set of affine points. The time parametrization is
existential in `IsPeriodicOrbit` and does not occur in the counted type.
-/

noncomputable section
open Set Metric Filter Topology
namespace I41

abbrev Plane := ℝ × ℝ
abbrev Orbit := Set Plane

def lam : ℝ := 1 / Real.sqrt 3

def base : QuadField :=
  ⟨0, lam, -1, 1, 0, 0, 0, 1, lam, 2 * lam, 1, 0⟩

def parabola (x : ℝ) : ℝ := x ^ 2 / 2 - lam * x - (1 + lam ^ 2) / 2

def arc (x : ℝ) : PoincareDisc := poincareEmbed (x, parabola x)

def saddle : PoincareDisc := poincareEmbed (-2 * lam, 2 / 3)

def q : PoincareDisc := northPole

/-- The two branches are marked separately. Their time orientations are
from q to the saddle and from the saddle to q respectively. -/
def incoming : Set PoincareDisc := closure (arc '' Iio (-2 * lam))
def outgoing : Set PoincareDisc := closure (arc '' Ioi (-2 * lam))
def graphic : Set PoincareDisc := incoming ∪ outgoing

lemma lam_pos : 0 < lam := by unfold lam; positivity

lemma lam_sq : lam ^ 2 = 1 / 3 := by
  rw [lam, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

lemma eval_base (x y : ℝ) :
    base.eval (x, y) = (lam * x - y + x^2, x + lam*y + 2*lam*x^2 + x*y) := by
  simp [base, QuadField.eval, sub_eq_add_neg]

lemma arc_continuous : Continuous arc :=
  continuous_poincareEmbed.comp (show Continuous (fun x : ℝ => (x, parabola x)) by
    unfold parabola; fun_prop)

lemma saddle_eq : saddle = arc (-2 * lam) := by
  unfold saddle arc parabola
  congr 2
  nlinarith [lam_sq]

lemma saddle_incoming : saddle ∈ incoming := by
  rw [saddle_eq]
  exact (image_closure_subset_closure_image arc_continuous)
    (mem_image_of_mem arc (show -2 * lam ∈ closure (Iio (-2 * lam)) by simp))

lemma saddle_outgoing : saddle ∈ outgoing := by
  rw [saddle_eq]
  exact (image_closure_subset_closure_image arc_continuous)
    (mem_image_of_mem arc (show -2 * lam ∈ closure (Ioi (-2 * lam)) by simp))

lemma arc_mem (x : ℝ) : arc x ∈ graphic := by
  rcases lt_trichotomy x (-2 * lam) with h | h | h
  · exact Or.inl (subset_closure (mem_image_of_mem _ h))
  · rw [h, ← saddle_eq]; exact Or.inl saddle_incoming
  · exact Or.inr (subset_closure (mem_image_of_mem _ h))

lemma graphic_nonempty : graphic.Nonempty := ⟨_, arc_mem 0⟩

lemma graphic_closed : IsClosed graphic := isClosed_closure.union isClosed_closure

lemma graphic_compact : IsCompact graphic := graphic_closed.isCompact

lemma graphic_eq : graphic = closure (range arc) := by
  refine le_antisymm (union_subset ?_ ?_)
    (closure_minimal (range_subset_iff.mpr arc_mem) graphic_closed)
  · exact closure_mono (image_subset_range _ _)
  · exact closure_mono (image_subset_range _ _)

/-- Signed normal velocity relative to (1.2). -/
lemma parabola_drift (x y : ℝ) :
    (base.eval (x,y)).2 - (x - lam) * (base.eval (x,y)).1 = 2*x*(y - parabola x) := by
  rw [eval_base]
  dsimp [parabola]
  ring

lemma parabola_speed (x : ℝ) :
    (base.eval (x,parabola x)).1 = (x + 2*lam)^2 / 2 := by
  rw [eval_base]
  dsimp [parabola]
  nlinarith [lam_sq]

lemma oriented_speed {x : ℝ} (h : x ≠ -2 * lam) :
    0 < (base.eval (x,parabola x)).1 := by
  rw [parabola_speed]
  have hn : x + 2*lam ≠ 0 := by intro he; apply h; linarith
  exact div_pos (sq_pos_of_ne_zero hn) (by norm_num)

lemma equilibrium_on_arc_iff (x : ℝ) :
    base.eval (x,parabola x) = 0 ↔ x = -2 * lam := by
  constructor
  · intro h
    by_contra hx
    simpa [h] using oriented_speed hx
  · rintro rfl
    have h : (base.eval (-2*lam,parabola (-2*lam))).1 = 0 := by
      rw [parabola_speed]; ring
    exact Prod.ext h (by simpa only [h, mul_zero, sub_self, sub_zero, Prod.snd_zero] using parabola_drift (-2*lam) (parabola (-2*lam)))

/-- The metric on the hemisphere is the round great-circle metric. -/
def distanceToGraphic (Γ : Orbit) : ℝ :=
  hausdorffDist (poincareEmbed '' Γ) graphic

def counted (F : QuadField) (δ : ℝ) : Set Orbit :=
  {Γ | IsLimitCycle F Γ ∧ distanceToGraphic Γ < δ}

def n (F : QuadField) (δ : ℝ) : ℕ∞ := (counted F δ).encard

def multiplicityCount (F : QuadField) (δ : ℝ) : ℕ∞ :=
  cycleMultiplicityIn F (fun Γ => distanceToGraphic Γ < δ)

def cyclicity : ℕ∞ :=
  ⨅ (V : Set QuadField) (_ : IsOpen V) (_ : base ∈ V) (δ : ℝ) (_ : 0 < δ),
    ⨆ (F : QuadField) (_ : F ∈ V), n F δ

def Upper : Prop :=
  ∃ V : Set QuadField, IsOpen V ∧ base ∈ V ∧ ∃ δ > 0, ∀ F ∈ V, n F δ ≤ 3

def UpperWithMultiplicity : Prop :=
  ∃ V : Set QuadField, IsOpen V ∧ base ∈ V ∧ ∃ δ > 0, ∀ F ∈ V, multiplicityCount F δ ≤ 3

def Sharp : Prop :=
  ∀ U ∈ 𝓝 base, ∀ δ > 0, ∃ F ∈ U, ∃ Γ : Fin 3 → Orbit,
    Function.Injective Γ ∧ ∀ i, IsPeriodicOrbit F (Γ i) ∧
      IsHyperbolic F (Γ i) ∧ distanceToGraphic (Γ i) < δ

/-- Main target, with no inputs. This is a proposition, not a proof. -/
def Theorem11 : Prop := Upper ∧ Sharp ∧ cyclicity = 3

lemma orbit_nonempty {F : QuadField} {Γ : Orbit} (hΓ : IsPeriodicOrbit F Γ) :
    Γ.Nonempty := by
  rcases hΓ with ⟨γ, _, _, _, _, rfl, _⟩
  exact range_nonempty _

lemma finite_hausdorff {F : QuadField} {Γ : Orbit} (hΓ : IsPeriodicOrbit F Γ) :
    hausdorffEDist (poincareEmbed '' Γ) graphic ≠ ⊤ :=
  hausdorffEDist_ne_top_of_nonempty_of_bounded ((orbit_nonempty hΓ).image _)
    graphic_nonempty ((periodicOrbit_isCompact hΓ).image continuous_poincareEmbed).isBounded
    graphic_compact.isBounded

/-- Both inclusions, with the same radius, for the actual geometric image. -/
theorem hausdorff_inclusions {F : QuadField} {Γ : Orbit} {δ : ℝ}
    (hΓ : IsPeriodicOrbit F Γ) (h : distanceToGraphic Γ < δ) :
    (∀ z ∈ Γ, ∃ p ∈ graphic, dist (poincareEmbed z) p < δ) ∧
    (∀ p ∈ graphic, ∃ z ∈ Γ, dist (poincareEmbed z) p < δ) := by
  constructor
  · intro z hz
    exact exists_dist_lt_of_hausdorffDist_lt (mem_image_of_mem _ hz) h (finite_hausdorff hΓ)
  · intro p hp
    obtain ⟨_, ⟨z,hz,rfl⟩, hd⟩ :=
      exists_dist_lt_of_hausdorffDist_lt' hp h (finite_hausdorff hΓ)
    exact ⟨z,hz,hd⟩

theorem hyperbolic_is_limit {F : QuadField} {Γ : Orbit}
    (hp : IsPeriodicOrbit F Γ) (hh : IsHyperbolic F Γ) : IsLimitCycle F Γ := by
  obtain ⟨p,hp'⟩ := orbit_nonempty hp
  obtain ⟨_, _, _, _, _, hr⟩ := exists_isFirstReturnMap_of_periodicOrbit hp hp'
  apply isLimitCycle_of_returnMultiplicity_lt_top hr
  rw [← limitCycleMultiplicity_eq_returnMultiplicity hr,
    (isHyperbolic_iff_limitCycleMultiplicity_eq_one hp).mp hh]
  simp

theorem three_le_count {F : QuadField} {δ : ℝ} {Γ : Fin 3 → Orbit}
    (hinj : Function.Injective Γ)
    (h : ∀ i, IsPeriodicOrbit F (Γ i) ∧ IsHyperbolic F (Γ i) ∧ distanceToGraphic (Γ i) < δ) :
    3 ≤ n F δ := by
  have hsub : range Γ ⊆ counted F δ := by
    rintro _ ⟨i, rfl⟩
    exact ⟨hyperbolic_is_limit (h i).1 (h i).2.1, (h i).2.2⟩
  have hle := encard_mono hsub
  rw [hinj.encard_range] at hle
  simpa [n] using hle

theorem cyclicity_eq_three (hu : Upper) (hl : Sharp) : cyclicity = 3 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨V,ho,hv,δ,hδ,h⟩ := hu
    exact iInf_le_of_le V (iInf_le_of_le ho (iInf_le_of_le hv
      (iInf_le_of_le δ (iInf_le_of_le hδ (iSup_le fun F => iSup_le (h F))))))
  · refine le_iInf fun V => le_iInf fun ho => le_iInf fun hv =>
      le_iInf fun δ => le_iInf fun hδ => ?_
    obtain ⟨F,hF,Γ,hi,h⟩ := hl V (ho.mem_nhds hv) δ hδ
    exact le_iSup_of_le F (le_iSup_of_le hF (three_le_count hi h))

end I41
