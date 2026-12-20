module

public import I41.Finite.Return

@[expose] public section

/-! First exits of actual periodic trajectories, with a left derivative
test at the exit. No Jordan curve argument is needed. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41.Capture
open Circuit I41.Finite

lemma first_exit {P : ℝ → Prop} (ho : IsOpen {t | P t}) (h₀ : ∀ᶠ t in 𝓝[>] (0:ℝ), P t)
    (he : ∃ t > 0, ¬ P t) :
    ∃ L > 0, (∀ t ∈ Ioo (0:ℝ) L, P t) ∧ ¬ P L := by
  obtain ⟨d,hd,hout⟩ := he
  obtain ⟨a,ha,h₁⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h₀
  have had : a < d := lt_of_not_ge (fun h => hout (h₁ ⟨hd,h⟩))
  obtain ⟨L,⟨hL,hL'⟩,hmin⟩ := (isCompact_Icc.inter_right ho.isClosed_compl).exists_isLeast
    (show (Icc a d ∩ {t | P t}ᶜ).Nonempty from ⟨d,right_mem_Icc.mpr had.le,hout⟩)
  refine ⟨L,lt_of_lt_of_le ha hL.1,fun t ht => ?_,hL'⟩
  rcases le_total t a with h|h
  · exact h₁ ⟨ht.1,h⟩
  by_contra hn
  exact ht.2.not_ge (hmin ⟨⟨h,ht.2.le.trans hL.2⟩,hn⟩)

lemma closed_end {P : ℝ → Prop} {L : ℝ} (hL : 0 < L)
    (hi : ∀ t ∈ Ioo (0:ℝ) L, P t) : ∀ᶠ t in 𝓝[<] L, P t :=
  (eventually_mem_set.mpr (Ioo_mem_nhdsLT hL)).mono hi

lemma leaves_up {f : ℝ → ℝ} {d t : ℝ} (hf : HasDerivAt f d t) (hd : 0 < d) :
    ∀ᶠ x in 𝓝[>] t, f t < f x := by
  have h := hf.tendsto_slope.mono_left (show 𝓝[>] t ≤ 𝓝[≠] t from
    nhdsWithin_mono _ (fun _ h => (show t < _ from h).ne'))
  filter_upwards [h.eventually_const_lt hd,self_mem_nhdsWithin] with x hx hxt
  rw [slope_def_field,lt_div_iff₀ (sub_pos.mpr (show t < x from hxt)),zero_mul] at hx
  exact sub_pos.mp hx

lemma left_max {f : ℝ → ℝ} {d t : ℝ} (hf : HasDerivAt f d t)
    (h : ∀ᶠ x in 𝓝[<] t, f x ≤ f t) : 0 ≤ d := by
  have ht := hf.tendsto_slope.mono_left (show 𝓝[<] t ≤ 𝓝[≠] t from
    nhdsWithin_mono _ (fun _ h => (show _ < t from h).ne))
  refine ge_of_tendsto ht ?_
  filter_upwards [h,self_mem_nhdsWithin] with x hx hxt
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr hx) (sub_nonpos.mpr (show x < t from hxt).le)

lemma left_min {f : ℝ → ℝ} {d t : ℝ} (hf : HasDerivAt f d t)
    (h : ∀ᶠ x in 𝓝[<] t, f t ≤ f x) : d ≤ 0 := by
  exact neg_nonneg.mp (left_max hf.neg (h.mono fun _ hx => neg_le_neg hx))

variable {F : QuadField} {Γ : Orbit} {γ : ℝ → Plane} {T t : ℝ} {q z : Plane} {Q : Set Plane}

def Solves (F : QuadField) (γ : ℝ → Plane) := ∀ t, HasDerivAt γ (F.eval (γ t)) t

lemma Solves.cont (p : Solves F γ) : Continuous γ := continuous_iff_continuousAt.mpr
  fun t => (p t).continuousAt
lemma Solves.fst (p : Solves F γ) (t : ℝ) : HasDerivAt (fun x => (γ x).1) (F.eval (γ t)).1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (p t)
lemma Solves.snd (p : Solves F γ) (t : ℝ) : HasDerivAt (fun x => (γ x).2) (F.eval (γ t)).2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (p t)

lemma periodic_visit (p : IsMinimalPeriodParam F Γ γ T) (hq : q ∈ Γ) :
    ∃ u ∈ Ioc 0 T, γ u = q := by
  have hγ : Function.Periodic γ T := p.2.2.1
  rw [p.2.2.2.1] at hq
  obtain ⟨u,rfl⟩ := hq
  obtain ⟨n,hn,_⟩ := existsUnique_add_zsmul_mem_Ico p.1 u 0
  have he := hγ.zsmul n u
  rcases hn.1.eq_or_lt with h|h
  · rw [← h] at he
    exact ⟨T,right_mem_Ioc.mpr p.1,by simpa using (hγ 0).trans he⟩
  exact ⟨_,⟨h,by simpa using hn.2.le⟩,he⟩

lemma on_orbit (hΓ : IsPeriodicOrbit F Γ) (hq : q ∈ Γ) (p : Traverse F Q q z) :
    z ∈ Γ := by
  obtain ⟨γ,T,h₀,hT⟩ := exists_isMinimalPeriodParam hΓ q hq
  obtain ⟨_,d,hd,u,hu₀,hu,_,_,hdu,_⟩ := p
  have h := quadField_ode_unique isPreconnected_Icc (left_mem_Icc.mpr hd.le)
    (fun t _ => (hT.2.1 t).hasDerivWithinAt) hdu (h₀.trans hu₀.symm) d (right_mem_Icc.mpr hd.le)
  rw [hT.2.2.2.1]
  exact ⟨d,h.trans hu⟩

lemma same_orbit {Δ : Orbit} (hΓ : IsPeriodicOrbit F Γ) (hΔ : IsPeriodicOrbit F Δ)
    (hq : q ∈ Γ) (hp : q ∈ Δ) : Γ = Δ := by
  obtain ⟨γ,_,h₀,hT⟩ := exists_isMinimalPeriodParam hΓ q hq
  obtain ⟨η,_,h₁,hS⟩ := exists_isMinimalPeriodParam hΔ q hp
  have h := funext (quadField_ode_unique_univ hT.2.1 hS.2.1 (h₀.trans h₁.symm))
  rw [hT.2.2.2.1,hS.2.2.2.1,h]

end I41.Capture
