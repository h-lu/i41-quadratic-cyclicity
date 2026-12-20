module

public import I41.Reduction.Shared
public import I41.Circuit.Closed

@[expose] public section

/-! Reverse realization on the full interval. Every zero of the actual
displacement gives one isolated orbit, independently of whether it lies
inside a smaller prescribed Hausdorff neighborhood. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41.Reduction
open Circuit Capture I41.Finite

variable {F : QuadField} {A : Aff} {c δ : ℝ} {θ : Params}
  {b : Block} {w : Windows b} {B : ℝ → ℝ} {Γ Δ : Orbit} {h k : ℝ}

lemma OnSection.hit (p : OnSection w F A θ B Γ h) : onRay b A h ∈ Γ := by
  obtain ⟨_,_,_,_,hp,_⟩ := p.germ
  exact hp.1

lemma OnSection.fixed (p : OnSection w F A θ B Γ h) : back b θ B h = h :=
  (sub_eq_zero.mp p.zero).symm

lemma OnSection.isolated (p : OnSection w F A θ B Γ h) (r : Return w θ B) :
    IsLimitCycle F Γ := by
  obtain ⟨_,_,_,_,hp,_⟩ := p.germ
  apply isLimitCycle_of_returnMultiplicity_lt_top hp
  rw [← limitCycleMultiplicity_eq_returnMultiplicity hp,p.multiplicity]
  exact (weight_eq r p.domain).ge.trans_lt (ENat.natCast_lt_top _)

lemma OnSection.same_input (p : OnSection w F A θ B Γ h) (q : OnSection w F A θ B Γ k) :
    h = k := by
  have he := A.symm.injective (singleton_eq_singleton_iff.mp (p.unique.symm.trans q.unique))
  exact (chart_affine (v:=b.δ) p.domain.1.1.1).2.symm.trans
    ((congrArg Z he).trans (chart_affine q.domain.1.1.1).2)

theorem every_zero (hc : 0 < c) (he : F.pushforward A c = field θ)
    (r : Return w θ B) (hh : h ∈ W w θ) (hz : I41.Count.delta b θ B h = 0) :
    ∃! Γ, IsLimitCycle F Γ ∧ OnSection w F A θ B Γ h := by
  have hfix : back b θ B h = h := (sub_eq_zero.mp hz).symm
  have ht := r.traverse hh
  rw [hfix] at ht
  obtain ⟨S,hr⟩ := ht
  obtain ⟨_,hu,γ,T,hγ,h₀,_⟩ := hr.closed (r.starts hh)
  obtain ⟨P,τ,ε,hP⟩ := exists_isFirstReturnMap h₀ hγ (face_transverse r.good hh.1.1.1).ne
  have hg := actual_germ r hh hfix hP
  have hp := QuadField.isFirstReturnMap_pushforward (A:=A.symm) (inv_pos.mpr hc) hP
  rw [undo_field hc he] at hp
  have hs : OnSection w F A θ B (A.symm '' S) h := by
    refine ⟨hh,?_,hz,⟨_,P,_,ε,hp,hg⟩,?_⟩
    · rw [sectionRay,← image_inter A.symm.injective,hu,image_singleton]
      rfl
    · rw [limitCycleMultiplicity_eq_returnMultiplicity hp]
      obtain ⟨_,_,_,hε,hc',_,hp₀,_⟩ := hP
      exact (germ_multiplicity hh.1.1.1 hε hc' hp₀ (by simp [Capture.shift,hfix]) hg).symm
  have hi := hs.isolated r
  exact ⟨_,⟨hi,hs⟩,fun _ q => same_orbit q.1.1 hi.1 q.2.hit hs.hit⟩

lemma OnSection.multiplier (p : OnSection w F A θ B Γ h) (r : Return w θ B) :
    floquetMultiplier F Γ = deriv (back b θ B) h := by
  obtain ⟨_,P,_,ε,hP,hg⟩ := p.germ
  rw [floquetMultiplier_eq_deriv hP]
  obtain ⟨_,_,_,hε,hc,_,_,_⟩ := hP
  have hP' := ((hc.contDiffAt (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε)).differentiableAt
    (by simp)).hasDerivAt
  have h₀ : 0 < h := p.domain.1.1.1
  have hu : HasDerivAt (coord h) (deriv (coord h) 0) 0 :=
    ((coord_smooth (by simpa using h₀.ne')).differentiableAt (by simp)).hasDerivAt
  have hf := ((r.smooth p.domain).differentiableAt (by norm_num)).hasDerivAt
  have hs : HasDerivAt (Capture.shift (back b θ B) h) (deriv (back b θ B) h) 0 := by
    have hh := hf.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_add h) (add_zero _).symm
    exact (hh.sub_const h).congr_deriv (by simp)
  have h₁ := hu.comp_of_eq 0 hs (by simp [Capture.shift,p.fixed])
  have h₂ := hP'.comp_of_eq 0 hu (coord_zero h).symm
  have he := (h₁.congr_of_eventuallyEq hg.symm).unique h₂
  exact mul_right_cancel₀ (coord_d h₀) (he.symm.trans (mul_comm _ _))

theorem OnSection.observables (p : OnSection w F A θ B Γ h) (r : Return w θ B) :
    floquetMultiplier F Γ = exp (I41.Count.logSlope b θ B h) ∧
    deriv (I41.Count.delta b θ B) h = 1 - floquetMultiplier F Γ ∧
    (IsHyperbolic F Γ ↔ deriv (I41.Count.delta b θ B) h ≠ 0) ∧
    (IsAttracting F Γ ↔ I41.Count.logSlope b θ B h < 0) ∧
    (IsRepelling F Γ ↔ 0 < I41.Count.logSlope b θ B h) := by
  obtain ⟨_,_,q⟩ := r.closing
  have he := (q.closing.delta_deriv r.good p.domain).deriv
  have hb := ((r.smooth p.domain).differentiableAt (by norm_num)).hasDerivAt
  have hd : deriv (I41.Count.delta b θ B) h = 1 - deriv (back b θ B) h :=
    ((hasDerivAt_id' h).sub hb).deriv
  rw [← p.multiplier r] at hd
  have hm := sub_right_inj.mp (hd.symm.trans he)
  refine ⟨hm,hd,?_,?_,?_⟩
  · rw [IsHyperbolic,hd,sub_ne_zero,ne_comm]
  · rw [IsAttracting,hm,and_iff_right (exp_pos _),exp_lt_one_iff]
  · rw [IsRepelling,hm,one_lt_exp_iff]

/-- Characterization using only the physical orbit and its intersection
with the original section on the right side of the graphic. -/
theorem zero_iff_unique_orbit (hc : 0 < c) (he : F.pushforward A c = field θ)
    (r : Return w θ B) (hh : h ∈ W w θ) :
    I41.Count.delta b θ B h = 0 ↔
    ∃! Γ, IsLimitCycle F Γ ∧ Γ ∩ sectionRay b A = {onRay b A h} := by
  constructor
  · intro hz
    obtain ⟨Γ,⟨hp,hq⟩,_⟩ := every_zero hc he r hh hz
    refine ⟨Γ,⟨hp,hq.unique⟩,fun Δ hd => ?_⟩
    have ha : onRay b A h ∈ Δ ∩ sectionRay b A := hd.2.symm ▸ mem_singleton _
    exact same_orbit hd.1.1 hp.1 ha.1 hq.hit
  · rintro ⟨Γ,⟨hp,hq⟩,_⟩
    have ha : onRay b A h ∈ Γ ∩ sectionRay b A := hq.symm ▸ mem_singleton _
    have ht := pull_traverse hc he (r.traverse hh)
    have h₁ : onRay b A (back b θ B h) ∈ Γ ∩ sectionRay b A :=
      ⟨on_orbit hp.1 ha.1 ht,mem_image_of_mem _ (r.ends hh)⟩
    rw [hq,mem_singleton_iff] at h₁
    have hb : 0 < back b θ B h := (face_range (interior_subset (r.image hh))).1
    apply sub_eq_zero.mpr
    exact (chart_affine (v:=b.δ) hh.1.1.1).2.symm.trans
      ((congrArg Z (A.symm.injective h₁.symm)).trans (chart_affine hb).2)

theorem Shared.zero_iff (s : Shared w F δ A c θ B) (hn : (periodicNear F δ).Nonempty)
    (hh : h ∈ W w θ) :
    I41.Count.delta b θ B h = 0 ↔
    ∃! Γ, IsLimitCycle F Γ ∧ Γ ∩ sectionRay b A = {onRay b A h} :=
  zero_iff_unique_orbit s.speed s.change (s.actual hn) hh

end I41.Reduction
