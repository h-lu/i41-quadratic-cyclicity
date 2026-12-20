module

public import I41.Capture.Cross
public import I41.Capture.Obstruction

@[expose] public section

/-! A strictly increasing first intersection map is the identity on a
finite invariant set. Transversality on the compact section gives the
required finiteness for each periodic orbit. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41.Capture
open Circuit I41.Finite

lemma finite_fixed {S : Set ℝ} {f : ℝ → ℝ} (hs : S.Finite) (hf : MapsTo f S S)
    (hm : StrictMonoOn f S) {x : ℝ} (hx : x ∈ S) : f x = x := by
  rcases lt_trichotomy (f x) x with h|h|h
  · have hu : {y ∈ S | f y < y}.Finite := hs.subset fun _ hp => hp.1
    obtain ⟨y,⟨hy,he⟩,hl⟩ := hu.isCompact.exists_isLeast ⟨x,hx,h⟩
    exact (he.not_ge (hl ⟨hf hy,hm (hf hy) hy he⟩)).elim
  · exact h
  · have hu : {y ∈ S | y < f y}.Finite := hs.subset fun _ hp => hp.1
    obtain ⟨y,⟨hy,he⟩,hl⟩ := hu.isCompact.exists_isGreatest ⟨x,hx,h⟩
    exact (he.not_ge (hl ⟨hf hy,hm hy (hf hy) he⟩)).elim

lemma finite_zero {S : Set ℝ} {f : ℝ → ℝ} (hs : IsCompact S)
    (h : ∀ t ∈ S, f t = 0 ∧ ∃ d ≠ 0, HasDerivAt f d t) : S.Finite := by
  apply hs.finite
  refine isDiscrete_iff_forall_mem_exists_isOpen.mpr fun t ht => ?_
  obtain ⟨_,d,hd,hf⟩ := h t ht
  have he : ∀ᶠ u in 𝓝 t, u ≠ t → f u ≠ 0 :=
    eventually_nhdsWithin_iff.mp (hf.eventually_ne (c:=0) hd)
  obtain ⟨U,hu,ho,hm⟩ := mem_nhds_iff.mp he
  refine ⟨U,ho,?_⟩
  ext u
  constructor
  · exact fun h' => by_contra fun hn => hu h'.1 hn (h u h'.2).1
  · rintro rfl
    exact ⟨hm,ht⟩

variable {b : Block} {w : Windows b} {θ : Params} {Γ : Orbit} {B : ℝ → ℝ} {h : ℝ}

lemma finite_hits (g : Good b θ) (w : Windows b) (p : IsPeriodicOrbit (field θ) Γ) :
    (Hits w Γ).Finite := by
  obtain ⟨p₀,hp₀⟩ := orbit_nonempty p
  obtain ⟨γ,T,_,hp⟩ := exists_isMinimalPeriodParam p _ hp₀
  have hγ : Solves (field θ) γ := hp.2.1
  let S := Icc 0 T ∩ (γ ⁻¹' (affine b.δ '' w.plus.core))
  have hc : IsCompact (affine b.δ '' w.plus.core) := by
    refine isCompact_Icc.image_of_continuousOn ?_
    intro z hz
    have hz' := (face_range (k:=w.plus) hz).1
    exact ((continuousAt_const.div continuousAt_id hz'.ne').prodMk
      (continuousAt_const.div continuousAt_id hz'.ne')).continuousWithinAt
  have hS : IsCompact S := isCompact_Icc.inter_right (hc.isClosed.preimage hγ.cont)
  have hf : S.Finite := by
    refine finite_zero (f:=fun u => (γ u).1-b.δ*(γ u).2) hS ?_
    rintro t ⟨_,z,hz,he⟩
    have hd := (hγ.fst t).sub ((hγ.snd t).const_mul b.δ)
    refine ⟨?_,_,?_,hd⟩
    · rw [← he,affine];dsimp;ring
    · have hm := face_transverse g (face_range hz).1
      rw [he,det2_apply,mul_one,mul_comm _ b.δ] at hm
      exact hm.ne
  refine (hf.image (fun t => Z (γ t))).subset ?_
  intro z hz
  obtain ⟨t,ht,he⟩ := periodic_visit hp hz.2
  refine ⟨t,⟨Ioc_subset_Icc_self ht,z,hz.1,he.symm⟩,?_⟩
  change Z (γ t) = z
  rw [he];exact (chart_affine (face_range hz.1).1).2

structure Located (w : Windows b) (θ : Params) (Γ : Orbit) : Prop where
  periodic : IsPeriodicOrbit (field θ) Γ
  seed : (Hits w Γ).Nonempty
  roof : NoRoof b Γ
  window : LeftWindow w Γ
  finite : Enclosed θ Γ

namespace Located
lemma passage (p : Located w θ Γ) (r : Ready w θ B) (hh : h ∈ Hits w Γ) :
    h ∈ W w θ ∧ exitHeight b θ h ∈ w.minus.core ∧ affine (-b.δ) (exitHeight b θ h) ∈ Γ :=
  hit_passage r.good p.periodic p.roof p.window hh

theorem passing (p : Located w θ Γ) (r : Ready w θ B) : (neck θ).Passing := by
  obtain ⟨_,hh⟩ := p.seed
  obtain ⟨_,hz,hm⟩ := p.passage r hh
  obtain ⟨u,hu,hq⟩ := r.enter _ (Ioo_subset_Icc_self (w.minus.core_sub hz))
  exact p.finite.passing r.stable p.periodic hu (on_orbit p.periodic hm hq)

theorem actual (p : Located w θ Γ) (r : Ready w θ B) : Return w θ B :=
  r.passing (p.passing r)

theorem fixed (p : Located w θ Γ) (r : Ready w θ B) (hh : h ∈ Hits w Γ) :
    back b θ B h = h := by
  have hr := p.actual r
  have hs : Hits w Γ ⊆ W w θ := fun _ h₁ => (p.passage r h₁).1
  refine finite_fixed (finite_hits r.good w p.periodic) ?_ (hr.strict.mono hs) hh
  exact fun _ hz => ⟨interior_subset (hr.image (hs hz)),on_orbit p.periodic hz.2 (hr.traverse (hs hz))⟩

theorem prime (p : Located w θ Γ) (r : Ready w θ B) (hh : h ∈ Hits w Γ) :
    Γ ∩ ray b = {affine b.δ h} ∧
      ∃ γ T, IsMinimalPeriodParam (field θ) Γ γ T ∧ γ 0 = affine b.δ h := by
  have hr := p.actual r
  have hw := (p.passage r hh).1
  obtain ⟨S,hS⟩ := hr.traverse hw
  rw [p.fixed r hh] at hS
  obtain ⟨_,hI,γ,L,hL,he,_⟩ := hS.closed (hr.starts hw)
  have hm : affine b.δ h ∈ S := hL.2.2.2.1.symm ▸ ⟨0,he⟩
  have heq := same_orbit p.periodic (isPeriodicOrbit_of_isMinimalPeriodParam hL) hh.2 hm
  rw [heq]
  exact ⟨hI,γ,L,hL,he⟩

end Located

end I41.Capture
