module

public import I41.Marked.Vertices

@[expose] public section

/-! The sphere curve in original time, with the two ends joined at q.
The equatorial defining function has a zero of order exactly two. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Marked

def east (t : ℝ) := -t - lam*t^2
def north (t : ℝ) := (1 + 3*lam*t) + ((7*lam^2 - 1)/4)*t^2
def altitude (t : ℝ) := t^2/2
def homogeneous (t : ℝ) := vec3 (east t) (north t) (altitude t)

lemma homogeneous_ne (t : ℝ) : homogeneous t ≠ 0 := by
  intro he
  by_cases ht : t = 0
  · have h := congrArg (fun v : Vec3 => v 1) he
    simp [homogeneous,north,ht] at h
  · have h := congrArg (fun v : Vec3 => v 2) he
    simp [homogeneous,altitude,ht] at h

def joined (t : ℝ) : PoincareDisc :=
  normalizeDisc (homogeneous t) (homogeneous_ne t) (by
    simp only [homogeneous,vec3_2,altitude]
    positivity)

lemma joined_zero : joined 0 = q := by
  apply PoincareDisc.val_injective
  simp [joined,homogeneous,normalizeDisc,norm_vec3,east,north,altitude,q,northPole]

lemma joined_seen {t : ℝ} (ht : t ≠ 0) : joined t = seen t := by
  let r := 2/t^2
  have hr : 0 < r := div_pos two_pos (sq_pos_of_ne_zero ht)
  have he : homogeneous t =
      vec3 ((path t).1/r) ((path t).2/r) (1/r) := by
    unfold homogeneous
    congr 1 <;>
      simp only [east,north,altitude,path,parabola,abscissa,r] <;>
      field_simp <;> ring
  have h₁ := homogeneous_ne t
  rw [he] at h₁
  have h₂ := normalizeDisc_poincareEmbed_pre hr h₁ (by simp only [vec3_2]; positivity)
  apply PoincareDisc.val_injective
  change ‖homogeneous t‖⁻¹ • homogeneous t = (seen t).val
  rw [he]
  exact congrArg PoincareDisc.val h₂

lemma joined_branches :
    closure (joined '' Ioi 0) = incoming ∧ closure (joined '' Iio 0) = outgoing := by
  have h₁ : EqOn joined seen (Ioi 0) := fun _ ht => joined_seen (ne_of_gt ht)
  have h₂ : EqOn joined seen (Iio 0) := fun _ ht => joined_seen (ne_of_lt ht)
  rw [h₁.image_eq,h₂.image_eq,left_image,right_image]
  exact ⟨rfl,rfl⟩

lemma components :
    HasDerivAt east (-1) 0 ∧ HasDerivAt north (3*lam) 0 ∧ HasDerivAt altitude 0 0 := by
  have hi := hasDerivAt_id' (0:ℝ)
  have hu := hi.fun_pow 2
  refine ⟨?_,?_,?_⟩
  · exact (hi.neg.sub (hu.const_mul lam)).congr_deriv (by norm_num)
  · exact (((hi.const_mul (3*lam)).const_add 1).add
      (hu.const_mul ((7*lam^2-1)/4))).congr_deriv (by norm_num)
  · exact (hu.div_const 2).congr_deriv (by norm_num)

lemma homogeneous_deriv : HasDerivAt homogeneous (vec3 (-1) (3*lam) 0) 0 := by
  obtain ⟨hx,hy,hz⟩ := components
  have hd := ((hx.smul_const (vec3 1 0 0)).add (hy.smul_const (vec3 0 1 0))).add
    (hz.smul_const (vec3 0 0 1))
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · ext i; fin_cases i <;> simp
  · filter_upwards with t
    ext i; fin_cases i <;> simp [homogeneous]

lemma radius_deriv : HasDerivAt (fun t => ‖homogeneous t‖) (3*lam) 0 := by
  obtain ⟨hx,hy,hz⟩ := components
  have hd := ((hx.fun_pow 2).add (hy.fun_pow 2)).add (hz.fun_pow 2)
  have hr := hd.sqrt (by norm_num [east,north,altitude])
  refine (hr.congr_deriv ?_).congr_of_eventuallyEq ?_
  · norm_num [east,north,altitude]
  · filter_upwards with t
    exact norm_vec3 _ _ _

theorem joined_tangent :
    HasDerivAt (fun t => (joined t).val) (vec3 (-1) 0 0) 0 := by
  have h := (radius_deriv.inv (norm_ne_zero_iff.mpr (homogeneous_ne 0))).smul homogeneous_deriv
  refine h.congr_deriv ?_
  ext i; fin_cases i <;> norm_num [homogeneous,east,north,altitude,norm_vec3]

/-- A regular equator coordinate in the chart based at the north pole. -/
def vertical (p : PoincareDisc) := p.val 2 / p.val 1

lemma vertical_joined : vertical ∘ joined = fun t => t^2/2 / north t := by
  funext t
  have hr : ‖homogeneous t‖ ≠ 0 := norm_ne_zero_iff.mpr (homogeneous_ne t)
  change (‖homogeneous t‖⁻¹ * altitude t) / (‖homogeneous t‖⁻¹ * north t) = _
  exact mul_div_mul_left _ _ (inv_ne_zero hr)

theorem equator_contact : analyticOrderAt (vertical ∘ joined) 0 = 2 := by
  rw [vertical_joined]
  have ha : AnalyticAt ℝ (fun t => t^2/2 / north t) (0:ℝ) := by
    unfold north; fun_prop (disch := norm_num)
  change _ = ((2:ℕ) : ℕ∞)
  refine ha.analyticOrderAt_eq_natCast.mpr ⟨fun t => (1/2) / north t,
    by unfold north; fun_prop (disch := norm_num),by norm_num [north],?_⟩
  filter_upwards with t
  rw [smul_eq_mul]
  ring

theorem marked_contact :
    joined 0 = q ∧
    closure (joined '' Ioi 0) = incoming ∧ closure (joined '' Iio 0) = outgoing ∧
    HasDerivAt (fun t => (joined t).val) (vec3 (-1) 0 0) 0 ∧
    analyticOrderAt (vertical ∘ joined) 0 = 2 :=
  ⟨joined_zero,joined_branches.1,joined_branches.2,joined_tangent,equator_contact⟩

end I41.Marked
