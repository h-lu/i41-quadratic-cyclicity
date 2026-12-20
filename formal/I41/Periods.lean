module

public import I41.Hausdorff
public import I41.Marked.Contact

@[expose] public section

/-! Genuine periods in the original affine time. Uniform continuity of
the flow on a prescribed time interval about the constant saddle
solution forces long periods. Only the reverse Hausdorff inclusion is
needed in this argument. The base field itself cannot make the passage. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41
open Circuit Capture I41.Finite I41.Reduction Marked

theorem no_base_periodic : ∃ δ > 0, periodicNear base δ = ∅ := by
  obtain ⟨b,w,G,hg⟩ := exists_ready
  obtain ⟨η,hη,hh⟩ := near_located w
  obtain ⟨δ,hδ,hd⟩ := fixed_transport hη
  refine ⟨δ,hδ,eq_empty_of_forall_notMem fun Γ hΓ => ?_⟩
  have hp : IsPeriodicOrbit (field Circuit.center) (fixed '' Γ) := by
    change IsPeriodicOrbit origin _
    rw [← canonicalize_base,canonicalize]
    exact (QuadField.isPeriodicOrbit_pushforward (inv_pos.mpr (mul_pos two_pos lam_pos))).mpr hΓ.1
  have h := (hh.self_of_nhds _ hp (hd _ _ hΓ.1 hΓ.2)).passing hg.self_of_nhds
  have ha := h (1/2) (by norm_num [Lower.T])
  change 0 < force Circuit.center (axis (1/2)) at ha
  rw [axis_half,force_center] at ha
  norm_num at ha

lemma saddle_eval : base.eval finitePoint = 0 := by
  have he := (equilibrium_on_arc_iff _).mpr (rfl : -2*lam = -2*lam)
  have h : finitePoint = (-2*lam,parabola (-2*lam)) := poincareEmbed_injective saddle_eq
  exact h.symm ▸ he

lemma stay_near {M η : ℝ} (hM : 0 < M) (hη : 0 < η) :
    ∀ᶠ p : QuadField × Plane in 𝓝 (base,finitePoint),
      ∀ γ : ℝ → Plane, γ 0 = p.2 → (∀ t, HasDerivAt γ (p.1.eval (γ t)) t) →
      ∀ t ∈ Icc 0 M, dist (γ t) finitePoint < η := by
  have ha := le_refl (0:ℝ)
  obtain ⟨sol⟩ := exists_parametricODESolution (lam₀:=base) (u₀:=fun _ => finitePoint)
    ha hM.le isOpen_univ contDiff_quadField_eval.contDiffOn (fun _ _ => trivial) rfl
    (by intro t ht;rw [saddle_eval];exact (hasDerivAt_const t _).hasDerivWithinAt)
  have hc := (sol.contDiff_solMap.continuousAt).eventually (Metric.ball_mem_nhds _ hη)
  filter_upwards [hc,sol.solMap_zero,sol.solMap_derivWithin] with p hnear hz hd γ hγ hode t ht
  let f (t : ℝ) := sol.solMap p (clampIcc 0 M hM.le t)
  have hclamp (u) (hu : u ∈ Icc 0 M) : clampIcc 0 M hM.le u = ⟨u,hu⟩ :=
    Subtype.ext (clampIcc_of_mem hM.le hu)
  have hf (u) (hu : u ∈ Icc 0 M) : HasDerivWithinAt f (p.1.eval (f u)) (Icc 0 M) u := by
    change HasDerivWithinAt f (p.1.eval (sol.solMap p (clampIcc 0 M hM.le u))) _ _
    rw [hclamp u hu]
    exact hd hM.le ⟨u,hu⟩
  have he : γ 0 = f 0 := by
    unfold f
    rw [hclamp _ (left_mem_Icc.mpr hM.le),hz ha hM.le,hγ]
  have hu := quadField_ode_unique isPreconnected_Icc (left_mem_Icc.mpr hM.le)
    (fun t _ => (hode t).hasDerivWithinAt) hf he t ht
  rw [hu]
  unfold f
  rw [hclamp t ht]
  have he' := (ContinuousMap.dist_apply_le_dist ⟨t,ht⟩).trans_lt (Metric.mem_ball.mp hnear)
  rw [sol.solMap_self] at he'
  exact he'

lemma shifted_hit {T : ℝ} {γ : ℝ → Plane} (hT : 0 < T) (hp : Periodic γ T)
    (s u : ℝ) : ∃ t ∈ Ico 0 T, γ (t+s) = γ u := by
  obtain ⟨k,hk,_⟩ := existsUnique_add_zsmul_mem_Ico hT (u-s) 0
  refine ⟨u-s+k • T,by simpa using hk,?_⟩
  rw [show u-s+k • T+s = u+k • T by abel]
  exact hp.zsmul k u

lemma saddle_separated : 0 < dist saddle q := by
  apply dist_pos.mpr
  intro he
  have h : 0 < saddle.val 2 := poincareEmbed_val_2_pos finitePoint
  rw [he] at h
  simp [q,northPole] at h

/-- A uniform time estimate using just two marked visits. T need not be
minimal. Both the field and the time are in the original coordinates. -/
theorem long_period_of_visits {M : ℝ} (hM : 0 < M) :
    ∃ δ > 0, ∀ᶠ F in 𝓝 base, ∀ (γ : ℝ → Plane) (T : ℝ), 0 < T →
      (∀ t, HasDerivAt γ (F.eval (γ t)) t) → Periodic γ T →
      (∃ s, dist (poincareEmbed (γ s)) saddle < δ) →
      (∃ u, dist (poincareEmbed (γ u)) q < δ) → M < T := by
  obtain ⟨r,hr,hs⟩ := Metric.continuousAt_iff.mp
    (continuous_poincareEmbed.continuousAt (x:=finitePoint)) _ (half_pos saddle_separated)
  obtain ⟨a,ha,hf⟩ := Metric.eventually_nhds_iff.mp (stay_near hM hr)
  obtain ⟨d,hd,hp⟩ := Metric.continuousAt_iff.mp
    (project_continuousAt (poincareEmbed_val_2_pos finitePoint).ne') _ ha
  refine ⟨min d (dist saddle q/2),lt_min hd (half_pos saddle_separated),?_⟩
  filter_upwards [Metric.ball_mem_nhds base ha] with F hF γ T hT hγ hper hs₁ hs₂
  obtain ⟨s,hs₁⟩ := hs₁
  obtain ⟨u,hs₂⟩ := hs₂
  obtain ⟨t,ht,he⟩ := shifted_hit hT hper s u
  by_contra! h
  have hx := hp (lt_min_iff.mp hs₁).1
  rw [project_embed,project_embed] at hx
  have hn : dist (F,γ s) (base,finitePoint) < a := by
    rw [Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hF) hx
  have hg (v : ℝ) : HasDerivAt (fun t => γ (t+s)) (F.eval (γ (v+s))) v := by
    have hd := (hγ (v+s)).scomp v ((hasDerivAt_id' v).add_const s)
    rw [one_smul] at hd
    exact hd
  have hy := hf hn (fun t => γ (t+s)) (by simp) hg t ⟨ht.1,ht.2.le.trans h⟩
  rw [he] at hy
  have h₁ : dist (poincareEmbed (γ u)) saddle < dist saddle q/2 := hs hy
  have h₂ := (lt_min_iff.mp hs₂).2
  have h₃ := dist_triangle saddle (poincareEmbed (γ u)) q
  rw [dist_comm saddle (poincareEmbed _)] at h₃
  linarith only [h₁,h₂,h₃]

/-- Uniform over all periodic images approaching the complete graphic.
The neighbourhood of fields is independent of the orbit. -/
theorem long_prime_period (M : ℝ) :
    ∃ δ > 0, ∀ᶠ F in 𝓝 base, ∀ Γ ∈ periodicNear F δ, ∀ γ T,
      IsMinimalPeriodParam F Γ γ T → M < T := by
  obtain ⟨δ,hδ,h⟩ := long_period_of_visits (show 0 < max M 1 from lt_max_of_lt_right zero_lt_one)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h] with F hh Γ hΓ γ T ht
  have ha := (hausdorff_inclusions hΓ.1 hΓ.2).2
  obtain ⟨p,hp,hd⟩ := ha _ (Or.inl saddle_incoming)
  obtain ⟨z,hz,hq⟩ := ha _ (Or.inl Lower.q_incoming)
  obtain ⟨hT,hγ,hper,he,_⟩ := ht
  rw [he] at hp hz
  obtain ⟨s,rfl⟩ := hp
  obtain ⟨u,rfl⟩ := hz
  exact (le_max_left M 1).trans_lt (hh γ T hT hγ hper ⟨s,hd⟩ ⟨u,hq⟩)

theorem long_first_return (M : ℝ) :
    ∃ δ > 0, ∀ᶠ F in 𝓝 base, ∀ Γ ∈ periodicNear F δ, ∀ p n T P τ ε,
      IsFirstReturnMap F Γ p n T P τ ε → M < τ 0 := by
  obtain ⟨δ,hδ,h⟩ := long_prime_period M
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h] with F hh Γ hΓ p n T P τ ε hp
  obtain ⟨_,⟨γ,_,ht⟩,_,_,_,_,_,he,_⟩ := hp
  rw [he]
  exact hh _ hΓ _ _ ht

theorem prime_period_tendsto {α : Type*} {l : Filter α} {F : α → QuadField} {Γ : α → Orbit}
    {γ : α → ℝ → Plane} {T : α → ℝ}
    (hf : Tendsto F l (𝓝 base)) (hd : Tendsto (fun a => distanceToGraphic (Γ a)) l (𝓝 0))
    (hp : ∀ᶠ a in l, IsMinimalPeriodParam (F a) (Γ a) (γ a) (T a)) :
    Tendsto T l atTop := by
  refine Filter.tendsto_atTop.mpr fun M => ?_
  obtain ⟨δ,hδ,h⟩ := long_prime_period M
  filter_upwards [hf.eventually h,hd.eventually (gt_mem_nhds hδ),hp] with a hs ha ht
  have horb : IsPeriodicOrbit (F a) (Γ a) :=
    ⟨_,_,ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.1,ht.2.2.2.2.1⟩
  exact (hs _ ⟨horb,ha⟩ _ _ ht).le

end I41
