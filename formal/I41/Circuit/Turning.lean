module

public import I41.Circuit.Chart

@[expose] public section

/-! Excluding turns without presupposing transversality. The product DG
has a strictly decreasing integrating-factor transform on every genuine
crossing. Its unique zero is already forced by the signs of G. -/

noncomputable section
open Set Filter Topology Real Function MeasureTheory
namespace I41.Circuit

lemma strictly_falling_zero {L : ℝ} (hL : 0 ≤ L) {a y : ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 L)) (hy : ContinuousOn y (Icc 0 L))
    (hd : ∀ t ∈ Ioo 0 L, ∃ r < 0, HasDerivAt y (r - a t * y t) t)
    {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) (ys : y s = 0) (yt : y t = 0) :
    s = t := by
  let g := fun x => a (clampIcc 0 L hL x)
  have hg : Continuous g :=
    (continuousOn_iff_continuous_domRestrict.mp ha).comp (continuous_clampIcc 0 L hL)
  let w := fun x => exp (∫ u in (0:ℝ)..x, g u)
  have hw (x : ℝ) : HasDerivAt w (w x * g x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).exp
  have h : StrictAntiOn (fun x => w x * y x) (Icc 0 L) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) ((show ContinuousOn w _ from
      fun x _ => (hw x).continuousAt.continuousWithinAt).mul hy)
    intro x hx
    rw [interior_Icc] at hx
    obtain ⟨r,hr,hdx⟩ := hd x hx
    rw [((hw x).mul hdx).deriv,show g x = a x by simp [g,clampIcc_of_mem hL (Ioo_subset_Icc_self hx)]]
    have hneg := mul_neg_of_pos_of_neg (show 0 < w x from exp_pos _) hr
    linarith
  exact h.injOn hs ht (by simp [ys,yt])

variable {b : Block} {θ : Params} {h L : ℝ} {v z : ℝ → ℝ}

namespace Passage

lemma v_cont (p : Passage b θ h L v z) : ContinuousOn v (Icc 0 L) :=
  fun t ht => (p.horizontal t ht).continuousWithinAt

lemma z_cont (p : Passage b θ h L v z) : ContinuousOn z (Icc 0 L) :=
  fun t ht => (p.vertical t ht).continuousWithinAt

lemma G_cont (p : Passage b θ h L v z) : ContinuousOn (fun t => G θ (v t) (z t)) (Icc 0 L) := by
  have := p.v_cont
  have := p.z_cont
  unfold G R S
  fun_prop

lemma D_cont (p : Passage b θ h L v z) : ContinuousOn (fun t => D θ (v t) (z t)) (Icc 0 L) := by
  have := p.v_cont
  have := p.z_cont
  unfold D M ell
  fun_prop

lemma z_pos (p : Passage b θ h L v z) (hh : 0 < h) {t : ℝ} (ht : t ∈ Icc 0 L) :
    0 < z t := by
  have hd := ode_integrating_factor p.time.le p.G_cont.neg
    (continuousOn_const (c := (0:ℝ))) p.z_cont (by
      intro x hx
      exact ((p.vertical x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hx)).congr_deriv (by simp only [Pi.neg_apply]; ring)) t ht
  rw [hd,p.init]
  simpa using mul_pos (exp_pos (-(∫ u in (0:ℝ)..t, G θ (v u) (z u)))) hh

lemma moving (p : Passage b θ h L v z) {t : ℝ} (ht : t ∈ Icc 0 L)
    (hD : D θ (v t) (z t) = 0) (hG : G θ (v t) (z t) = 0) : False := by
  let γ := fun s => (v s,z s)
  have h0 : raw θ (γ t) = 0 := by simp [raw,γ,hD,hG]
  obtain ⟨K,hK⟩ := (raw_smooth θ).contDiffOn.exists_lipschitzOnWith
    (by simp) b.box_convex b.box_compact
  have hs : Icc 0 t ⊆ Icc 0 L := Icc_subset_Icc_right ht.2
  have he : EqOn γ (fun _ => γ t) (Icc 0 t) := by
    refine ODE_solution_unique_of_mem_Icc_left (v := fun _ => raw θ)
      (s := fun _ => b.box) (fun _ _ => hK)
      ((p.v_cont.prodMk p.z_cont).mono hs) ?_ (fun x hx => p.inside x (hs (Ioc_subset_Icc_self hx)))
      continuousOn_const ?_ (fun _ _ => p.inside t ht) rfl
    · intro x hx
      have hm := hs (Ioc_subset_Icc_self hx)
      exact ((p.horizontal x hm).prodMk (p.vertical x hm)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨hx.1,hm.2⟩)
    · intro x _
      rw [h0]
      exact hasDerivWithinAt_const _ _ _
  have hs' : Icc t L ⊆ Icc 0 L := Icc_subset_Icc_left ht.1
  have he' : EqOn γ (fun _ => γ t) (Icc t L) := by
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => raw θ)
      (s := fun _ => b.box) (fun _ _ => hK)
      ((p.v_cont.prodMk p.z_cont).mono hs') ?_ (fun x hx => p.inside x (hs' (Ico_subset_Icc_self hx)))
      continuousOn_const ?_ (fun _ _ => p.inside t ht) rfl
    · intro x hx
      have hm := hs' (Ico_subset_Icc_self hx)
      exact ((p.horizontal x hm).prodMk (p.vertical x hm)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hm.1,hx.2⟩)
    · intro x _
      rw [h0]
      exact hasDerivWithinAt_const _ _ _
  have eq : v 0 = v L := congrArg Prod.fst
    ((he (left_mem_Icc.mpr ht.1)).trans (he' (right_mem_Icc.mpr ht.2)).symm)
  rw [p.start,p.finish] at eq
  linarith [b.δpos]

end Passage


lemma Passage.D_deriv (p : Passage b θ h L v z) {t : ℝ} (ht : t ∈ Ioo 0 L) :
    HasDerivAt (fun x => D θ (v x) (z x))
      (-Dv θ (v t) (z t)*D θ (v t) (z t)-ell θ (v t)*z t*G θ (v t) (z t)) t := by
  have hv := (p.horizontal t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hz := (p.vertical t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have ha := (((hv.pow 3).sub (hv.const_mul (θ 3))).sub_const (θ 2)).add
    ((((hv.const_mul (θ 0)).const_sub 1).add ((hv.pow 2).const_mul (θ 1))).mul hz)
  exact ha.congr_deriv (by simp only [Dv,ell,Pi.add_apply,Pi.pow_apply]; ring)

lemma Passage.G_deriv (p : Passage b θ h L v z) {t : ℝ} (ht : t ∈ Ioo 0 L) :
    HasDerivAt (fun x => G θ (v x) (z x))
      (-Gv θ (v t) (z t)*D θ (v t) (z t)-S θ (v t)*z t*G θ (v t) (z t)) t := by
  have hv := (p.horizontal t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hz := (p.vertical t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have ha := ((hv.const_add (θ 4)).add (hv.pow 2)).add ((hv.const_mul (θ 1)).mul hz)
  exact ha.congr_deriv (by unfold Gv S; ring)

lemma Passage.no_turn (p : Passage b θ h L v z) (g : Good b θ) (hh : 0 < h)
    {t : ℝ} (ht : t ∈ Icc 0 L) : D θ (v t) (z t) ≠ 0 := by
  intro hd
  have h₁ : 0 < G θ (v 0) (z 0) := by
    rw [p.start]
    exact (g.faces _ (p.inside _ (left_mem_Icc.mpr p.time.le)).2).1
  have h₂ : G θ (v L) (z L) < 0 := by
    rw [p.finish]
    exact (g.faces _ (p.inside _ (right_mem_Icc.mpr p.time.le)).2).2
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' p.time.le p.G_cont
    (show 0 ∈ Icc _ _ from ⟨h₂.le,h₁.le⟩)
  let a := fun u => Dv θ (v u) (z u)+S θ (v u)*z u
  have ha : ContinuousOn a (Icc 0 L) := by
    have := p.v_cont
    have := p.z_cont
    unfold a Dv S
    fun_prop
  have heq : s = t := by
    refine strictly_falling_zero p.time.le ha (p.D_cont.mul p.G_cont) ?_ hs ht
      (by simp only [Pi.mul_apply,he,mul_zero]) (by simp only [Pi.mul_apply,hd,zero_mul])
    intro u hu
    have hm := Ioo_subset_Icc_self hu
    have hc := p.inside _ hm
    have hp := p.z_pos hh hm
    have hl := g.ell_pos hc.1
    have hv := (g.sign _ hc.1 _ hc.2).1
    refine ⟨-(ell θ (v u)*z u*G θ (v u) (z u)^2 + Gv θ (v u) (z u)*D θ (v u) (z u)^2),
      neg_lt_zero.mpr ?_,((p.D_deriv hu).mul (p.G_deriv hu)).congr_deriv ?_⟩
    · by_cases h : D θ (v u) (z u) = 0
      · have hg := sq_pos_of_ne_zero (show G θ (v u) (z u) ≠ 0 from p.moving hm h)
        exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos hl hp) hg) (by positivity)
      · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hv (sq_pos_of_ne_zero h))
    · dsimp [a]
      ring
  exact p.moving ht hd (heq ▸ he)

theorem Passage.D_pos (p : Passage b θ h L v z) (g : Good b θ) (hh : 0 < h)
    {t : ℝ} (ht : t ∈ Icc 0 L) : 0 < D θ (v t) (z t) := by
  have h₀ : 0 < D θ (v 0) (z 0) := by
    rw [p.start,p.init,D]
    exact add_pos g.right (mul_pos (g.ell_pos b.span_right) hh)
  by_contra! hn
  have hs : Icc 0 t ⊆ Icc 0 L := Icc_subset_Icc_right ht.2
  obtain ⟨s,hs',he⟩ := intermediate_value_Icc' ht.1 (p.D_cont.mono hs)
    (show 0 ∈ Icc _ _ from ⟨hn,h₀.le⟩)
  exact p.no_turn g hh (hs hs') he

lemma Passage.strict (p : Passage b θ h L v z) (g : Good b θ) (hh : 0 < h) :
    StrictAntiOn v (Icc 0 L) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) p.v_cont
  intro t ht
  have hm := interior_subset ht
  rw [((p.horizontal t hm).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv]
  exact neg_lt_zero.mpr (p.D_pos g hh hm)


end I41.Circuit
