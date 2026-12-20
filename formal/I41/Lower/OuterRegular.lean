module

public import I41.Lower.OuterLimit
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! Regularity in all independent outer variables. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Lower
open Line

abbrev OuterArgs := ℝ × ℝ × ℝ × ℝ
abbrev Quaternary := ℝ → ℝ → ℝ → ℝ → ℝ
def unpack (F : Quaternary) (q : OuterArgs) := F q.1 q.2.1 q.2.2.1 q.2.2.2

namespace Plan

structure Regular (d : Plan) (ρ t v y : ℝ) : Prop where
  disc : 0 < rad ρ v y
  speed : 0 < d.G ρ t v y

variable {d : Plan} {ρ t v y : ℝ}

structure SmoothOuter (d : Plan) (q : OuterArgs) : Prop where
  pace : ContDiffAt ℝ 1 (unpack d.pace) q
  drive : ContDiffAt ℝ 1 (unpack d.drive) q
  toll : ContDiffAt ℝ 1 (unpack d.toll) q

lemma regular_local (h : d.Regular ρ t v y) :
    (∀ᶠ q : OuterArgs in 𝓝 (ρ,t,v,y), d.Regular q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
      SmoothOuter d (ρ,t,v,y) := by
  let q : OuterArgs := (ρ,t,v,y)
  let r := fun p : OuterArgs => p.1
  let u := fun p : OuterArgs => p.2.1
  let z := fun p : OuterArgs => p.2.2.1
  let b := fun p : OuterArgs => p.2.2.2
  have hr : ContDiffAt ℝ 1 r q := by unfold r; fun_prop
  have hu : ContDiffAt ℝ 1 u q := by unfold u; fun_prop
  have hz : ContDiffAt ℝ 1 z q := by unfold z; fun_prop
  have hb : ContDiffAt ℝ 1 b q := by unfold b; fun_prop
  have ha : ContDiffAt ℝ 1 (fun p => Line.A (u p)) q := smooth_A.contDiffAt.comp q hu
  have hB : ContDiffAt ℝ 1 (fun p => Line.B (u p)) q := smooth_B.contDiffAt.comp q hu
  have hc : ContDiffAt ℝ 1 (fun p => C (u p)) q := smooth_C.contDiffAt.comp q hu
  have hw : ContDiffAt ℝ 1 (fun p => w (u p)) q := smooth_w.contDiffAt.comp q hu
  have hk : ContDiffAt ℝ 1 (fun p => K (r p) (z p)) q := by unfold K; fun_prop
  have hd : ContDiffAt ℝ 1 (fun p => rad (r p) (z p) (b p)) q := by unfold rad; fun_prop
  have hQ : ContDiffAt ℝ 1 (fun p => Q (r p) (z p) (b p)) q :=
    contDiffAt_const.add (hd.sqrt h.disc.ne')
  have hY : ContDiffAt ℝ 1 (fun p => d.Yz (r p) (u p) (z p) (b p)) q := by
    unfold Yz Z
    fun_prop
  have hG : ContDiffAt ℝ 1 (fun p => d.G (r p) (u p) (z p) (b p)) q := by
    unfold G
    fun_prop (disch := exact (Q_pos _ _ _).ne')
  have hM : ContDiffAt ℝ 1 (fun p => d.M (r p) (u p) (z p) (b p)) q := by
    unfold M j
    fun_prop
  have hV : ContDiffAt ℝ 1 (fun p => d.V (r p) (u p) (z p) (b p)) q := by
    unfold V
    fun_prop
  have hC : ContDiffAt ℝ 1 (fun p => d.correction (r p) (u p) (z p) (b p)) q := by
    unfold correction
    fun_prop (disch := exact (Q_pos _ _ _).ne')
  have hp := (hw.mul hQ).div hG h.speed.ne'
  refine ⟨?_,hp,hp.mul hV,hp.mul hC⟩
  filter_upwards [hd.continuousAt.tendsto.eventually_const_lt h.disc,
    hG.continuousAt.tendsto.eventually_const_lt h.speed] with p h₁ h₂
  exact ⟨h₁,h₂⟩

lemma regular_zero (d : Plan) (hc : 1 < d.c) (t y : ℝ) : d.Regular 0 t 0 y :=
  ⟨by simp [rad,K],by rw [d.G_zero]; exact d.G₀_pos hc _⟩

lemma regular_edge (d : Plan) {y t : ℝ} (ht : t = -1 ∨ t = 1) (hy : y < 0) (v : ℝ) :
    d.Regular 0 t v y := by
  have hK : 0 ≤ K 0 v := by unfold K; positivity
  have hr : 0 < rad 0 v y := by
    unfold rad
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hK hy.le]
  obtain ⟨ha,hb,hc,_⟩ := edge ht
  refine ⟨hr,?_⟩
  simp [G,Yz,Z,ha,hb,hc]
  linarith [Q_gt hr]

lemma drives_edge (d : Plan) {t : ℝ} (ht : t = -1 ∨ t = 1) (v y : ℝ) :
    d.drive 0 t v y = 0 ∧ d.toll 0 t v y = 0 := by
  simp [drive,toll,pace,(edge ht).2.2.2]

variable {α : Type*} {l : Filter α} {r u z b : α → ℝ}

lemma regular_limits (h : d.Regular ρ t v y) (hr : Tendsto r l (𝓝 ρ))
    (hu : Tendsto u l (𝓝 t)) (hz : Tendsto z l (𝓝 v)) (hb : Tendsto b l (𝓝 y)) :
    (∀ᶠ i in l, d.Regular (r i) (u i) (z i) (b i)) ∧
    Tendsto (fun i => d.drive (r i) (u i) (z i) (b i)) l (𝓝 (d.drive ρ t v y)) ∧
    Tendsto (fun i => d.toll (r i) (u i) (z i) (b i)) l (𝓝 (d.toll ρ t v y)) := by
  have hp := hr.prodMk_nhds (hu.prodMk_nhds (hz.prodMk_nhds hb))
  obtain ⟨he,hs⟩ := regular_local h
  refine ⟨hp.eventually he,?_,?_⟩
  · simpa only [comp_def,unpack] using hs.drive.continuousAt.tendsto.comp hp
  · simpa only [comp_def,unpack] using hs.toll.continuousAt.tendsto.comp hp

lemma outer_limits (d : Plan) (hc : 1 < d.c) (hr : Tendsto r l (𝓝 0))
    (hu : Tendsto u l (𝓝 t)) (hb : Tendsto b l (𝓝 y))
    (ht : t ∈ closedI) (hs : t ∈ openI ∨ y < 0)
    (hz : ∀ᶠ i in l, r i*X (u i) ∈ Icc (-3:ℝ) 3) :
    (∀ᶠ i in l, d.Regular (r i) (u i) (r i*X (u i)) (b i)) ∧
    Tendsto (fun i => d.drive (r i) (u i) (r i*X (u i)) (b i)) l (𝓝 (d.drive 0 t 0 y)) ∧
    Tendsto (fun i => d.toll (r i) (u i) (r i*X (u i)) (b i)) l (𝓝 (d.toll 0 t 0 y)) := by
  by_cases hm : t ∈ openI
  · have hv := hr.mul ((smooth_X hm).continuousAt.tendsto.comp hu)
    rw [zero_mul] at hv
    exact regular_limits (d.regular_zero hc t y) hr hu hv hb
  have he : t = -1 ∨ t = 1 := by
    by_contra! hn
    exact hm ⟨ht.1.lt_of_ne (Ne.symm hn.1),ht.2.lt_of_ne hn.2⟩
  have hy := hs.resolve_left hm
  have hd := d.drives_edge he 0 y
  rw [hd.1,hd.2]
  have all : ∀ ε > 0, ∀ᶠ i in l, ∀ v ∈ Icc (-3:ℝ) 3,
      d.Regular (r i) (u i) v (b i) ∧ dist (d.drive (r i) (u i) v (b i)) 0 < ε ∧
        dist (d.toll (r i) (u i) v (b i)) 0 < ε := by
    intro ε hε
    refine compact_uniform isCompact_Icc fun v hv => ?_
    have hz' := (tendsto_snd (f := l) (g := 𝓝[Icc (-3:ℝ) 3] v)).mono_right nhdsWithin_le_nhds
    obtain ⟨h₁,h₂,h₃⟩ := regular_limits (d.regular_edge he hy v)
      (hr.comp tendsto_fst) (hu.comp tendsto_fst) hz' (hb.comp tendsto_fst)
    rw [(d.drives_edge he v y).1] at h₂
    rw [(d.drives_edge he v y).2] at h₃
    exact h₁.and ((Metric.tendsto_nhds.mp h₂ ε hε).and (Metric.tendsto_nhds.mp h₃ ε hε))
  exact ⟨((all 1 one_pos).and hz).mono fun _ h => (h.1 _ h.2).1,
    Metric.tendsto_nhds.mpr fun ε hε => ((all ε hε).and hz).mono fun _ h => (h.1 _ h.2).2.1,
    Metric.tendsto_nhds.mpr fun ε hε => ((all ε hε).and hz).mono fun _ h => (h.1 _ h.2).2.2⟩

end Plan
end I41.Lower
