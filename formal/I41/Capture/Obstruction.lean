module

public import I41.Capture.FirstExit

@[expose] public section

/-! A zero of the horizontal-nullcline forcing prevents a nearby
periodic orbit from passing the finite block. The argument uses only
the first contact with a vertical line and the barrier x + z ≤ ξ. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41.Capture
open Circuit I41.Finite I41.Count

def abscissa (q : Plane) := q.1+1

structure Enclosed (θ : Params) (Γ : Orbit) : Prop where
  walls : ∀ p ∈ Γ, abscissa p ∈ Finite.inner → |Finite.height θ p| ≠ rad
  left : ∀ p ∈ Γ, abscissa p = -rad → |Finite.height θ p| ≤ rad → 0 < Finite.height θ p
  beyond : ∃ p ∈ Γ, rad < abscissa p

variable {θ : Params} {Γ : Orbit} {u ξ t : ℝ} {γ : ℝ → Plane}

def x (γ : ℝ → Plane) (t : ℝ) := abscissa (γ t)
def z (θ : Params) (γ : ℝ → Plane) (t : ℝ) := Finite.height θ (γ t)

lemma x_d (p : Solves (field θ) γ) (t : ℝ) :
    HasDerivAt (x γ) ((field θ).eval (γ t)).1 t := (p.fst t).add_const _

lemma x_cont (p : Solves (field θ) γ) : Continuous (x γ) :=
  continuous_iff_continuousAt.mpr fun t => (x_d p t).continuousAt

lemma z_d (s : Stable θ) (p : Solves (field θ) γ) (hx : x γ t ∈ Finite.inner) :
    HasDerivAt (z θ γ)
      (n₁ θ (x γ t)*((field θ).eval (γ t)).1-((field θ).eval (γ t)).2) t :=
  (((s.safe hx zero_inner).derivative).comp t (x_d p t)).sub (p.snd t)

lemma reassemble (θ : Params) (γ : ℝ → Plane) (t : ℝ) :
    point θ (x γ t) (z θ γ t) = γ t := point_inverse θ (γ t)

lemma x_eq (p : Safe θ (x γ t) (z θ γ t)) :
    ((field θ).eval (γ t)).1 = speed θ (x γ t) (z θ γ t)*z θ γ t := by
  have h := p.first
  rw [reassemble] at h
  exact h

lemma z_eq (p : Safe θ (x γ t) (z θ γ t)) :
    n₁ θ (x γ t)*((field θ).eval (γ t)).1-((field θ).eval (γ t)).2 =
      speed θ (x γ t) (z θ γ t)*(force θ (x γ t)+drift θ (x γ t) (z θ γ t)*z θ γ t) := by
  have h := p.second
  rw [reassemble] at h
  exact h

lemma entrance_values (s : Stable θ) (hu : u ∈ (neck θ).input) :
    0 < u ∧ u < rad/4 := by
  have hl : 0 < (neck θ).a 0 := target_pos.trans s.entrance
  have ha : (neck θ).a 0 < rad/4 := by
    change force θ (axis 0) < _
    rw [axis_zero]; exact s.upper left_inner
  exact ⟨lt_trans (by positivity) hu.1,hu.2.trans ha⟩

def tube (θ : Params) (γ : ℝ → Plane) (ξ t : ℝ) :=
  x γ t ∈ Ioo (-rad) ξ ∧ |z θ γ t| < rad

lemma tubes_open (s : Stable θ) (p : Solves (field θ) γ) (hξ : ξ ∈ Finite.inner) :
    IsOpen {t | tube θ γ ξ t} := by
  refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
  have h : tube θ γ ξ t := ht
  have hx : x γ t ∈ Finite.inner := ⟨h.1.1.le,h.1.2.le.trans hξ.2⟩
  exact ((x_cont p).continuousAt.tendsto.eventually
    (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds h.1))).and
    ((z_d s p hx).continuousAt.abs.tendsto.eventually_lt_const h.2)

lemma inside_start (s : Stable θ) (p : Solves (field θ) γ)
    (hu : u ∈ (neck θ).input) (h₀ : γ 0 = point θ (-rad) u) (hξ : -rad < ξ) :
    ∀ᶠ t in 𝓝[>] 0, tube θ γ ξ t := by
  have hx : x γ 0 = -rad := by simp [x,abscissa,h₀,point,X]
  have hz : z θ γ 0 = u := by simp [z,Finite.height,h₀,point,X]
  have hi : x γ 0 ∈ Finite.inner := hx.symm ▸ left_inner
  obtain ⟨hu₁,hu₂⟩ := entrance_values s hu
  have hu' : z θ γ 0 ∈ Finite.inner := by
    rw [hz]
    exact small_inner ⟨hu₁,by linarith only [hu₁,hu₂]⟩
  have h := s.safe hi hu'
  have hd : 0 < ((field θ).eval (γ 0)).1 := by
    rw [x_eq h];exact mul_pos h.regular (hz.symm ▸ hu₁)
  have hl : |z θ γ 0| < rad := by rw [hz,abs_of_pos hu₁];linarith only [hu₁,hu₂]
  filter_upwards [leaves_up (x_d p 0) hd,((x_cont p).continuousAt.tendsto.eventually_lt_const
    (show x γ 0 < ξ by rwa [hx])).filter_mono nhdsWithin_le_nhds,
    ((z_d s p hi).continuousAt.abs.tendsto.eventually_lt_const hl).filter_mono nhdsWithin_le_nhds]
    with t h₁ h₂ h₃
  exact ⟨⟨hx ▸ h₁,h₂⟩,h₃⟩

variable {T L : ℝ}

lemma Enclosed.first_line (hΓ : Enclosed θ Γ) (s : Stable θ)
    (p : IsMinimalPeriodParam (field θ) Γ γ T)
    (hu : u ∈ (neck θ).input) (h₀ : γ 0 = point θ (-rad) u)
    (hξ : ξ ∈ Finite.inner) (hl : -rad < ξ) :
    ∃ L > 0, x γ L = ξ ∧ (∀ t ∈ Ioo 0 L, tube θ γ ξ t) ∧ |z θ γ L| < rad ∧ 0 ≤ z θ γ L := by
  have h : Solves (field θ) γ := p.2.1
  obtain ⟨v,hv,hv'⟩ := hΓ.beyond
  obtain ⟨a,ha,he⟩ := periodic_visit p hv
  have hout : ¬tube θ γ ξ a := by
    have hx : x γ a = abscissa v := congrArg abscissa he
    exact fun hn => hx.not_lt (lt_trans (hn.1.2.trans_le hξ.2) hv')
  obtain ⟨L,hL,hb,hf⟩ := first_exit (tubes_open s h hξ) (inside_start s h hu h₀ hl) ⟨a,ha.1,hout⟩
  have hq : γ L ∈ Γ := p.2.2.2.1.symm ▸ mem_range_self L
  have hne := closed_end hL hb
  have hxc := (x_cont h).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=L) (s:=Iio L))
  have hx₁ : -rad ≤ x γ L := ge_of_tendsto hxc (hne.mono fun _ hm => hm.1.1.le)
  have hx₂ : x γ L ≤ ξ := le_of_tendsto hxc (hne.mono fun _ hm => hm.1.2.le)
  have hxi : x γ L ∈ Finite.inner := ⟨hx₁,hx₂.trans hξ.2⟩
  have hz : |z θ γ L| ≤ rad := le_of_tendsto
    ((z_d s h hxi).continuousAt.abs.tendsto.mono_left nhdsWithin_le_nhds)
    (hne.mono fun _ hm => hm.2.le)
  have hz' := hz.lt_of_ne (hΓ.walls _ hq hxi)
  have hs := s.safe hxi (abs_le.mp hz)
  have hx₁' : -rad < x γ L := by
    refine hx₁.lt_of_ne fun heq => ?_
    have hd := left_min (x_d h L) (hne.mono fun _ hm => heq.ge.trans hm.1.1.le)
    rw [x_eq hs] at hd
    exact (mul_pos hs.regular (hΓ.left _ hq heq.symm hz)).not_ge hd
  have heq := hx₂.eq_or_lt.resolve_right fun hlt => hf ⟨⟨hx₁',hlt⟩,hz'⟩
  have hd := left_max (x_d h L) (hne.mono fun _ hm => hm.1.2.le.trans heq.ge)
  rw [x_eq hs] at hd
  exact ⟨L,hL,heq,hb,hz',nonneg_of_mul_nonneg_right hd hs.regular⟩

lemma force_bound (s : Stable θ) {a : ℝ} (ha : a ∈ Finite.inner) (hξ : ξ ∈ Finite.inner)
    (he : force θ ξ = 0) (hle : a ≤ ξ) : force θ a ≤ (ξ-a)/10 := by
  let f (u : ℝ) := -(u/10)
  have hf (u : ℝ) : HasDerivAt f (-(1/10)) u := ((hasDerivAt_id' u).div_const 10).neg
  have hsub : Icc a ξ ⊆ Finite.inner := Icc_subset_Icc ha.1 hξ.2
  have h : f ξ-f a ≤ force θ ξ-force θ a := by
    refine compare_change hle (fun u _ => (hf u).continuousAt.continuousWithinAt)
      (fun _ hu => (s.safe (hsub hu) zero_inner).force_deriv.continuousAt.continuousWithinAt) ?_
    intro u hu
    have hp := s.1 _ (hsub (Ioo_subset_Icc_self hu)) _ zero_inner
    exact ⟨_,_,hf _,hp.force_deriv.hasDerivAt,(abs_le.mp hp.vary).1⟩
  unfold f at h
  linarith only [he,h]

lemma inward (s : Stable θ) (hξ : ξ ∈ Finite.inner) (he : force θ ξ = 0)
    (ht : tube θ γ ξ t) (hu : ξ < x γ t+z θ γ t) :
    ((field θ).eval (γ t)).1+
      (n₁ θ (x γ t)*((field θ).eval (γ t)).1-((field θ).eval (γ t)).2) ≤ 0 := by
  have hx : x γ t ∈ Finite.inner := ⟨ht.1.1.le,ht.1.2.le.trans hξ.2⟩
  have p := s.1 _ hx _ (abs_le.mp ht.2.le)
  have hh := force_bound s hx hξ he ht.1.2.le
  have hz : 0 < z θ γ t := by linarith only [ht.1.2,hu]
  rw [z_eq p.toSafe,x_eq p.toSafe,← mul_add]
  apply mul_nonpos_of_nonneg_of_nonpos p.regular.le
  linarith only [hh,hu,hz,mul_le_mul_of_nonneg_right p.range.2 hz.le]

lemma Enclosed.no_root (hΓ : Enclosed θ Γ) (s : Stable θ)
    (p : IsPeriodicOrbit (field θ) Γ) (hu : u ∈ (neck θ).input)
    (h₀ : point θ (-rad) u ∈ Γ) (hξ : ξ ∈ Finite.inner) : force θ ξ ≠ 0 := by
  intro he
  have hs : |ξ| < rad/2 := lt_of_not_ge (fun hn => (s.lower hξ hn).ne' he)
  have hl : -rad < ξ := by linarith only [(abs_lt.mp hs).1,rad_pos]
  obtain ⟨γ,T,hγ,hP⟩ := exists_isMinimalPeriodParam p _ h₀
  have H : Solves (field θ) γ := hP.2.1
  obtain ⟨L,hL,hx,hi,hz,hz'⟩ := hΓ.first_line s hP hu hγ hξ hl
  have ha : x γ 0 = -rad := by simp [x,abscissa,hγ,point,X]
  have h₁ : z θ γ 0 = u := by simp [z,Finite.height,hγ,point,X]
  have hm (t : ℝ) (ht : t ∈ Icc 0 L) : x γ t ∈ Finite.inner := by
    rcases ht.1.eq_or_lt with h|h
    · rw [← h,ha];exact left_inner
    rcases ht.2.eq_or_lt with e|e
    · rw [e,hx];exact hξ
    exact ⟨(hi _ ⟨h,e⟩).1.1.le,(hi _ ⟨h,e⟩).1.2.le.trans hξ.2⟩
  have hb : x γ L+z θ γ L ≤ ξ := by
    have hc : ContinuousOn (z θ γ) (Icc 0 L) :=
      fun _ ht => (z_d s H (hm _ ht)).continuousAt.continuousWithinAt
    refine barrier hL.le ((x_cont H).continuousOn.add hc)
      (continuousOn_const (c:=ξ)) ?_ ?_
    · rw [Pi.add_apply,ha,h₁]
      linarith only [(entrance_values s hu).2,(abs_lt.mp hs).1,rad_pos]
    intro t ht hv
    exact ⟨_,_,(x_d H t).add (z_d s H (hm _ (Ioo_subset_Icc_self ht))),
      hasDerivAt_const t ξ,inward s hξ he (hi _ ht) hv⟩
  have H₀ : z θ γ L = 0 := by linarith only [hx,hb,hz']
  have HP := s.safe (hm L (right_mem_Icc.mpr hL.le)) (abs_le.mp hz.le)
  have hp := x_eq HP
  have hq := z_eq HP
  rw [H₀,mul_zero] at hp
  rw [hp,hx,he,H₀] at hq
  have hmem : γ L ∈ Γ := hP.2.2.2.1.symm ▸ mem_range_self L
  exact periodicOrbit_eval_ne_zero p _ hmem (Prod.ext hp (by simpa using hq))

theorem Enclosed.passing (hΓ : Enclosed θ Γ) (s : Stable θ)
    (p : IsPeriodicOrbit (field θ) Γ) (hu : u ∈ (neck θ).input)
    (h₀ : point θ (-rad) u ∈ Γ) : (neck θ).Passing := by
  intro t ht
  have hi : 0 < (neck θ).a 0 := target_pos.trans s.entrance
  by_contra! hn
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc' ht.1
    (s.ok.a_cont.mono (Icc_subset_Icc le_rfl ht.2)) (show 0 ∈ Icc ((neck θ).a t) ((neck θ).a 0)
      from ⟨hn,hi.le⟩)
  exact hΓ.no_root s p hu h₀ (axis_mem (show v ∈ Lower.T from ⟨hv.1,hv.2.trans ht.2⟩)) he

end I41.Capture
