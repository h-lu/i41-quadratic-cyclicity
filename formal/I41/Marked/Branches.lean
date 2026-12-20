module

public import I41.Lower.Hemisphere
public import I41.ConvexCapture

@[expose] public section

/-! The two marked positive half-orbits in the original time.
Their common finite endpoint and their only equatorial endpoint are
identified separately. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Marked
open Lower

lemma arc_injective : Injective arc :=
  fun _ _ h => congrArg Prod.fst (poincareEmbed_injective h)

lemma equator_iff {p : PoincareDisc} (hp : p ∈ graphic) : p.val 2 = 0 ↔ p = q := by
  rw [graphic_exact] at hp
  rcases hp with h|⟨x,rfl⟩
  · rw [show p = q from h]; simp [q,northPole]
  have h : (arc x).val 2 ≠ 0 := (poincareEmbed_val_2_pos _).ne'
  exact ⟨fun e => (h e).elim,fun e => by rw [e];rfl⟩

lemma arc_closure {x : ℝ} {S : Set ℝ} :
    arc x ∈ closure (arc '' S) ↔ x ∈ closure S := by
  refine ⟨fun hx => ?_,fun h => arc_continuous.continuousWithinAt.mem_closure_image h⟩
  have ha : ContinuousAt (fun p => (project p).1) (arc x) :=
    (project_continuousAt (poincareEmbed_val_2_pos _).ne').fst
  have hh := ha.continuousWithinAt.mem_closure_image hx
  simpa [image_image,arc] using hh

lemma incoming_iff (x : ℝ) : arc x ∈ incoming ↔ x ≤ -2*lam := by
  rw [incoming,arc_closure,closure_Iio];rfl

lemma outgoing_iff (x : ℝ) : arc x ∈ outgoing ↔ -2*lam ≤ x := by
  rw [outgoing,arc_closure,closure_Ioi];rfl

theorem endpoints : incoming ∩ outgoing = {saddle,q} := by
  ext p
  constructor
  · intro h
    have hp : p ∈ graphic := Or.inl h.1
    rw [graphic_exact] at hp
    rcases hp with e|⟨x,rfl⟩
    · exact Or.inr e
    have he := le_antisymm ((incoming_iff _).mp h.1) ((outgoing_iff _).mp h.2)
    exact Or.inl (by rw [he,saddle_eq])
  · rintro (rfl|h)
    · exact ⟨saddle_incoming,saddle_outgoing⟩
    · rw [show p = q from h];exact ⟨q_incoming,q_outgoing⟩

def abscissa (t : ℝ) := -2*lam-2/t
def path (t : ℝ) : Plane := (abscissa t,parabola (abscissa t))
def seen (t : ℝ) := poincareEmbed (path t)

lemma solution {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt path (base.eval (path t)) t := by
  have hx : HasDerivAt abscissa ((abscissa t+2*lam)^2/2) t := by
    convert (hasDerivAt_const t (-2*lam)).sub ((hasDerivAt_const t (2:ℝ)).div (hasDerivAt_id' t) ht)
      using 1
    · rfl
    unfold abscissa
    field_simp
    ring
  have hy := (((hx.fun_pow 2).div_const 2).sub (hx.const_mul lam)).sub_const ((1+lam^2)/2)
  convert hx.prodMk hy using 1
  · rfl
  apply Prod.ext
  · exact parabola_speed _
  · have h := parabola_drift (abscissa t) (parabola (abscissa t))
    rw [parabola_speed] at h
    dsimp [path]
    norm_num
    linarith only [h]

lemma left_image : seen '' Ioi 0 = arc '' Iio (-2*lam) := by
  apply le_antisymm
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨abscissa t,by
      change -2*lam-2/t < -2*lam
      exact sub_lt_self _ (div_pos two_pos ht),rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hd := sub_pos.mpr (show x < -2*lam from hx)
    refine ⟨2/(-2*lam-x),div_pos two_pos hd,?_⟩
    change arc (abscissa _) = arc x
    congr 1
    simp [abscissa]

lemma right_image : seen '' Iio 0 = arc '' Ioi (-2*lam) := by
  apply le_antisymm
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨abscissa t,by
      change -2*lam < -2*lam-2/t
      linarith only [div_neg_of_pos_of_neg (by norm_num : (0:ℝ) < 2) (show t < 0 from ht)],rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hd := sub_neg.mpr (show -2*lam < x from hx)
    refine ⟨2/(-2*lam-x),div_neg_of_pos_of_neg two_pos hd,?_⟩
    change arc (abscissa _) = arc x
    congr 1
    simp [abscissa]

lemma finite_limit {l : Filter ℝ} (h : Tendsto (fun t => t⁻¹) l (𝓝 0)) :
    Tendsto seen l (𝓝 saddle) := by
  have ht : Tendsto abscissa l (𝓝 (-2*lam)) := by
    unfold abscissa
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x:= -2*lam)).sub (h.const_mul 2)
  rw [saddle_eq]
  exact (arc_continuous.tendsto _).comp ht

def w (t : ℝ) := -lam*t-1
def den (t : ℝ) := (lam*t)^2 + (w t)^2
def v (t : ℝ) := 2*w t*(lam*t)/den t
def z (t : ℝ) := 2*(lam*t)^2/den t

lemma chart_seen {t : ℝ} (ht : t ≠ 0) : view 1 (v t) (z t) = seen t := by
  have hn := mul_ne_zero lam_pos.ne' ht
  have hd : 0 < den t := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hn) (sq_nonneg _)
  have hz : 0 < z t := div_pos (mul_pos two_pos (sq_pos_of_ne_zero hn)) hd
  let x := w t / (lam*t)
  have hv : v t = x*z t := by unfold v x z;field_simp
  have he : (x,1/z t-((1:ℝ)+1)/2) = curve 1 x := by
    refine Prod.ext rfl ?_
    change 1/z t-((1:ℝ)+1)/2 = (x^2-1)/2
    unfold x z
    field_simp [lam_pos.ne']
    unfold den
    ring
  have hx : 2*lam*x = abscissa t := by unfold x w abscissa;field_simp [lam_pos.ne']
  rw [hv,view_affine hz,he,original_curve,hx]
  rfl

lemma infinite_limit : Tendsto seen (𝓝[≠] (0:ℝ)) (𝓝 q) := by
  have hv : ContinuousAt v 0 := by unfold v den w;fun_prop (disch := norm_num)
  have hz : ContinuousAt z 0 := by unfold z den w;fun_prop (disch := norm_num)
  have h := view_limit (tendsto_const_nhds (x:=(1:ℝ))) hv.tendsto hz.tendsto
  rw [show v 0 = 0 by simp [v],show z 0 = 0 by simp [z],view_zero] at h
  exact (h.mono_left nhdsWithin_le_nhds).congr' (eventually_mem_nhdsWithin.mono fun _ ht => chart_seen ht)

/-- The oriented word q to saddle to q, in actual unscaled time. -/
theorem marked_word :
    (∀ t ≠ 0, HasDerivAt path (base.eval (path t)) t) ∧
    closure (seen '' Ioi 0) = incoming ∧ Tendsto seen (𝓝[>] 0) (𝓝 q) ∧
    Tendsto seen atTop (𝓝 saddle) ∧
    closure (seen '' Iio 0) = outgoing ∧ Tendsto seen atBot (𝓝 saddle) ∧
    Tendsto seen (𝓝[<] 0) (𝓝 q) := by
  refine ⟨fun _ ht => solution ht,by rw [left_image];rfl,?_,finite_limit tendsto_inv_atTop_zero,
    by rw [right_image];rfl,finite_limit tendsto_inv_atBot_zero,?_⟩
  · exact infinite_limit.mono_left (nhdsWithin_mono _ fun _ ht => ne_of_gt ht)
  · exact infinite_limit.mono_left (nhdsWithin_mono _ fun _ ht => ne_of_lt ht)

end I41.Marked
