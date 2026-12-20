module

public import I41.Capture.ToChart

@[expose] public section

/-! A periodic orbit entering the right window cannot turn back through
that face. The roof is excluded by proximity to the complete graphic. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41.Capture
open Circuit I41.Finite

def highInterior (b : Block) (p : Plane) :=
  1 < (2*b.top)*p.2 ∧ V p ∈ Ioo (-b.δ) b.δ

def NoRoof (b : Block) (Γ : Orbit) :=
  ∀ p ∈ Γ, 0 < p.2 → V p ∈ b.span → Z p ≠ 2*b.top

def LeftWindow {b : Block} (w : Windows b) (Γ : Orbit) :=
  ∀ p ∈ Γ, 0 < p.2 → V p = -b.δ → Z p ≤ 2*b.top → Z p ∈ w.minus.core

variable {b : Block} {w : Windows b} {θ : Params} {γ : ℝ → Plane} {t L h T : ℝ} {p : Plane} {Γ : Orbit}

lemma face_range {k : Face b} (hh : h ∈ k.core) : h ∈ Ioo 0 (b.top/2) :=
  ⟨k.lo_pos.trans (k.core_sub hh).1,(k.core_sub hh).2.trans k.hi_lt⟩

lemma V_cont (hp : 0 < p.2) : ContinuousAt V p := continuousAt_fst.div continuousAt_snd hp.ne'
lemma Z_cont (hp : 0 < p.2) : ContinuousAt Z p := continuousAt_const.div continuousAt_snd hp.ne'

lemma pos_y (he : 1 ≤ (2*b.top)*p.2) : 0 < p.2 :=
  pos_of_mul_pos_right (zero_lt_one.trans_le he) (mul_pos two_pos b.top_pos).le

lemma high_open (b : Block) : IsOpen {p | highInterior b p} := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  have h : highInterior b p := hp
  have hc : ContinuousAt (fun z : Plane => (2*b.top)*z.2) p := by fun_prop
  exact (hc.tendsto.eventually_const_lt h.1).and
    ((V_cont (pos_y h.1.le)).tendsto.eventually (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds h.2)))

lemma face_negative (g : Good b θ) (H : Solves (field θ) γ)
    (hp : 0 < (γ t).2) (he : V (γ t) = b.δ) :
    ∃ d < 0, HasDerivAt (fun u => V (γ u)) d t := by
  have hz : 0 < Z (γ t) := one_div_pos.mpr hp
  have hd : 0 < D θ (V (γ t)) (Z (γ t)) := by
    rw [he,D]
    exact add_pos g.right (mul_pos (g.ell_pos b.span_right) hz)
  exact ⟨_,mul_neg_of_neg_of_pos (neg_lt_zero.mpr hp) hd,V_d H hp⟩

lemma enters_chart (g : Good b θ) (H : Solves (field θ) γ)
    (hh : h ∈ Ioo 0 (b.top/2)) (h₀ : γ 0 = affine b.δ h) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), highInterior b (γ t) := by
  have hy : 0 < (γ 0).2 := by rw [h₀];exact one_div_pos.mpr hh.1
  have hx : V (γ 0) = b.δ := h₀.symm ▸ (chart_affine hh.1).1
  obtain ⟨d,hd,hd'⟩ := face_negative g H hy hx
  have hc : ContinuousAt (fun t => (2*b.top)*(γ t).2) 0 :=
    continuousAt_const.mul H.cont.continuousAt.snd
  have hs : 1 < (2*b.top)*(γ 0).2 := by
    rw [h₀,affine]
    change 1 < 2*b.top*(1/h)
    rw [← mul_div_assoc,lt_div_iff₀ hh.1]
    linarith only [hh.1,hh.2]
  have hl : -b.δ < V (γ 0) := by rw [hx];linarith [b.δpos]
  filter_upwards [(hc.tendsto.eventually_const_lt hs).filter_mono nhdsWithin_le_nhds,
    (hd'.continuousAt.tendsto.eventually_const_lt hl).filter_mono nhdsWithin_le_nhds,
    leaves_up hd'.neg (neg_pos.mpr hd)] with t h₁ h₂ h₃
  exact ⟨h₁,h₂,(neg_lt_neg_iff.mp h₃).trans_eq hx⟩

theorem crosses (g : Good b θ) (p : IsMinimalPeriodParam (field θ) Γ γ T)
    (hh : h ∈ Ioo 0 (b.top/2)) (h₀ : γ 0 = affine b.δ h) (hR : NoRoof b Γ) :
    ∃ L, Physical b θ h L γ := by
  have H : Solves (field θ) γ := p.2.1
  have hx : V (γ 0) = b.δ := h₀.symm ▸ (chart_affine hh.1).1
  have he : γ T = γ 0 := by simpa using p.2.2.1 0
  have hT : ¬highInterior b (γ T) := fun hm => hm.2.2.ne ((congrArg V he).trans hx)
  obtain ⟨L,hL,hi,hf⟩ := first_exit ((high_open b).preimage H.cont) (enters_chart g H hh h₀)
    ⟨T,p.1,hT⟩
  have ha : ∀ᶠ t in 𝓝[<] L, highInterior b (γ t) := closed_end hL hi
  have hc : ContinuousAt (fun t => (2*b.top)*(γ t).2) L :=
    continuousAt_const.mul H.cont.continuousAt.snd
  have h₁ : 1 ≤ (2*b.top)*(γ L).2 :=
    ge_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds) (ha.mono fun _ ht => ht.1.le)
  have hy := pos_y h₁
  have hv := (V_d H hy).continuousAt.tendsto.mono_left
    (show 𝓝[<] L ≤ 𝓝 L from nhdsWithin_le_nhds)
  have hn : V (γ L) ∈ b.span :=
    ⟨ge_of_tendsto hv (ha.mono fun _ ht => ht.2.1.le),le_of_tendsto hv (ha.mono fun _ ht => ht.2.2.le)⟩
  have hr : V (γ L) < b.δ := by
    refine hn.2.lt_of_ne fun heq => ?_
    obtain ⟨d,hd,hd'⟩ := face_negative g H hy heq
    exact hd.not_ge (left_max hd' (ha.mono fun _ ht => ht.2.2.le.trans heq.ge))
  have hm : γ L ∈ Γ := p.2.2.2.1.symm ▸ mem_range_self L
  have hu : 1 < (2*b.top)*(γ L).2 := h₁.lt_of_ne fun heq =>
    hR _ hm hy hn ((div_eq_iff hy.ne').mpr heq)
  have hL' : V (γ L) = -b.δ := (hn.1.eq_or_lt.resolve_right fun hlt => hf ⟨hu,hlt,hr⟩).symm
  refine ⟨L,H,h₀,hL,⟨hh.1,hh.2.le.trans (half_le_self b.top_pos.le)⟩,?_,hL'⟩
  intro t ht
  rcases ht.1.eq_or_lt with e|e
  · rw [← e]
    refine ⟨hx.symm ▸ b.span_right,?_⟩
    rw [h₀,affine]
    change 1 ≤ 2*b.top*(1/h)
    rw [← mul_div_assoc,le_div_iff₀ hh.1]
    linarith only [hh.1,hh.2]
  rcases ht.2.eq_or_lt with e'|e'
  · rw [e'];exact ⟨hn,h₁⟩
  exact ⟨Ioo_subset_Icc_self (hi _ ⟨e,e'⟩).2,(hi _ ⟨e,e'⟩).1.le⟩

def Hits (w : Windows b) (Γ : Orbit) := {h | h ∈ w.plus.core ∧ affine b.δ h ∈ Γ}

theorem hit_passage (g : Good b θ) (p : IsPeriodicOrbit (field θ) Γ)
    (hR : NoRoof b Γ) (hW : LeftWindow w Γ) (hh : h ∈ Hits w Γ) :
    h ∈ W w θ ∧ exitHeight b θ h ∈ w.minus.core ∧ affine (-b.δ) (exitHeight b θ h) ∈ Γ := by
  obtain ⟨γ,T,h₀,hγ⟩ := exists_isMinimalPeriodParam p _ hh.2
  obtain ⟨L,q⟩ := crosses g hγ (face_range hh.1) h₀ hR
  obtain ⟨r,v,z,hr,he⟩ := q.through
  have ht : Through b θ h := ⟨q.height,r,v,z,hr⟩
  have hL := right_mem_Icc.mpr q.pos.le
  have hm : γ L ∈ Γ := hγ.2.2.2.1.symm ▸ mem_range_self L
  have hZ := hW _ hm (q.high hL) q.finish (q.box hL).2.2
  have he' := (hr.exit_eq g ht.1.1).trans he
  refine ⟨⟨ht,w.plus.core_sub hh.1,w.minus.core_sub (he'.symm ▸ hZ)⟩,he'.symm ▸ hZ,?_⟩
  rw [he',← q.finish,affine_chart (q.high hL)]
  exact hm

lemma face_transverse (g : Good b θ) (hh : 0 < h) :
    det2 ((field θ).eval (affine b.δ h)) (b.δ,1) < 0 := by
  have hp : 0 < D θ b.δ h := add_pos g.right (mul_pos (g.ell_pos b.span_right) hh)
  have he := (raw_eval θ b.δ h hh.ne').1
  have hd := neg_lt_zero.mpr hp
  rw [he] at hd
  rw [det2_apply]
  simp only [mul_one]
  rw [mul_comm _ b.δ]
  exact neg_of_mul_neg_right hd (sq_nonneg h)

end I41.Capture
