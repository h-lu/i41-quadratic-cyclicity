module

public import I41.Capture.ChartNear

@[expose] public section

/-! Force a crossing of the right section without a flow-box theorem.
Minimize v over the compact portion of the orbit in the high strip
v ≥ δ. The minimum cannot lie on its roof or in its interior. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41.Capture
open Circuit I41.Finite

def incomingStrip (b : Block) := {p : Plane | 1 ≤ 2*b.top*p.2 ∧ b.δ*p.2 ≤ p.1}
def outside (b : Block) (p : Plane) :=
  1 < 2*b.top*p.2 ∧ b.δ < V p ∧ V p < 2*b.δ

def Incoming (b : Block) (θ : Params) :=
  ∀ v ∈ Icc b.δ (2*b.δ), 0 < M θ v ∧ 0 < ell θ v

variable {b : Block} {w : Windows b} {θ : Params} {Γ : Orbit} {ε : ℝ} {p : Plane}

lemma incoming_near (b : Block) : ∀ᶠ θ in 𝓝 Circuit.center, Incoming b θ := by
  refine uniform_near (P:=fun θ v => 0 < M θ v ∧ 0 < ell θ v) isCompact_Icc fun v hv => ?_
  have hm : Continuous (uncurry M) := by unfold uncurry M;fun_prop
  have hl : Continuous (uncurry ell) := by unfold uncurry ell;fun_prop
  have h₁ : 0 < uncurry M (Circuit.center,v) := by
    simpa [uncurry,M,Circuit.center] using pow_pos (b.δpos.trans_le hv.1) 3
  have h₂ : 0 < uncurry ell (Circuit.center,v) := by
    simp [uncurry,ell,Circuit.center]
    nlinarith [hv.2,b.small]
  exact (hm.continuousAt.tendsto.eventually_const_lt h₁).and
    (hl.continuousAt.tendsto.eventually_const_lt h₂)

lemma outside_open (b : Block) : IsOpen {p | outside b p} := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  have h : outside b p := hp
  have hc : ContinuousAt (fun q : Plane => 2*b.top*q.2) p := by fun_prop
  have hv := (V_cont (pos_y h.1.le)).tendsto
  exact (hc.tendsto.eventually_const_lt h.1).and
    ((hv.eventually_const_lt h.2.1).and (hv.eventually_lt_const h.2.2))

lemma outside_visit (b : Block) : ∃ η > 0, ∀ Γ, Near η Γ → ∃ p ∈ Γ, outside b p := by
  let v := 3*b.δ/2
  have h₁ : b.δ < v := by unfold v;linarith only [b.δpos]
  have h₂ : v < 2*b.δ := by unfold v;linarith only [b.δpos]
  have hp := b.δpos.trans h₁
  have hz := zΓ_pos hp.ne'
  have hu := zΓ_small (b:=b) (show |v| ≤ 2*b.δ by rw [abs_of_pos hp]; exact h₂.le)
  refine visits (x:=v/zΓ v) ((outside_open b).mem_nhds ?_)
  rw [← affine_zΓ hp.ne']
  change outside b (affine v (zΓ v))
  rw [outside,(chart_affine hz).1]
  refine ⟨?_,h₁,h₂⟩
  change 1 < 2*b.top*(1/zΓ v)
  rw [← mul_div_assoc,lt_div_iff₀ hz]
  linarith only [hu,hz]

lemma strip_closed (b : Block) : IsClosed (incomingStrip b) :=
  (isClosed_le continuous_const (continuous_const.mul continuous_snd)).inter
    (isClosed_le (continuous_const.mul continuous_snd) continuous_fst)

lemma outside_mem (h : outside b p) : p ∈ incomingStrip b :=
  ⟨h.1.le,(le_div_iff₀ (pos_y h.1.le)).mp h.2.1.le⟩

lemma incoming_speed (h : Incoming b θ) (hy : 0 < p.2)
    (hv : V p ∈ Icc b.δ (2*b.δ)) : 0 < D θ (V p) (Z p) :=
  add_pos (h _ hv).1 (mul_pos (h _ hv).2 (one_div_pos.mpr hy))

lemma not_interior_min (g : Incoming b θ) (hΓ : IsPeriodicOrbit (field θ) Γ)
    (hp : p ∈ Γ) (ho : outside b p) :
    ¬ IsMinOn V (Γ ∩ incomingStrip b) p := by
  intro hm
  obtain ⟨γ,T,h₀,hγ⟩ := exists_isMinimalPeriodParam hΓ _ hp
  have H : Solves (field θ) γ := hγ.2.1
  have ha : outside b (γ 0) := h₀.symm ▸ ho
  have hy := pos_y ha.1.le
  have hs := incoming_speed g hy ⟨ha.2.1.le,ha.2.2.le⟩
  have hv := leaves_up (V_d H hy).neg (neg_pos.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hy) hs))
  have he : ∀ᶠ t in 𝓝 (0:ℝ), outside b (γ t) :=
    H.cont.continuousAt.tendsto.eventually (eventually_mem_set.mpr ((outside_open b).mem_nhds ha))
  obtain ⟨t,ht,hv'⟩ := (hv.and (he.filter_mono nhdsWithin_le_nhds)).exists
  have hmem : γ t ∈ Γ := hγ.2.2.2.1.symm ▸ mem_range_self t
  exact (neg_lt_neg_iff.mp ht).not_ge (by
    change V (γ 0) ≤ V (γ t)
    rw [h₀]
    exact hm ⟨hmem,outside_mem hv'⟩)

lemma CloseChart.seed (hc : CloseChart b ε Γ) (hε : ε ≤ b.top/2) (hw : ε ≤ gap w.plus)
    (g : Incoming b θ) (hΓ : IsPeriodicOrbit (field θ) Γ)
    (ho : ∃ p ∈ Γ, outside b p) : (Hits w Γ).Nonempty := by
  obtain ⟨u,hu,hu'⟩ := ho
  have hs := (periodicOrbit_isCompact hΓ).inter_right (strip_closed b)
  obtain ⟨p,⟨hp,hp'⟩,hmin⟩ := hs.exists_isMinOn ⟨u,hu,outside_mem hu'⟩
    (show ContinuousOn V _ from fun _ hx => (V_cont (pos_y hx.2.1)).continuousWithinAt)
  have hy := pos_y hp'.1
  have hl : b.δ ≤ V p := (le_div_iff₀ hy).mpr hp'.2
  have hv : V p < 2*b.δ := lt_of_le_of_lt (hmin (show u ∈ Γ ∩ incomingStrip b from
    ⟨hu,outside_mem hu'⟩)) hu'.2.2
  have ha : |V p| ≤ 2*b.δ := by rw [abs_of_pos (b.δpos.trans_le hl)];exact hv.le
  have hz : Z p ≤ 2*b.top := (div_le_iff₀ hy).mpr hp'.1
  have hlow := hc.low hε hp hy ha hz
  have htop : 1 < 2*b.top*p.2 := (div_lt_iff₀ hy).mp (show Z p < 2*b.top by
    linarith only [hlow,b.top_pos])
  have he : V p = b.δ := (hl.eq_or_lt.resolve_right fun hlt =>
    not_interior_min g hΓ hp ⟨htop,hlt,hv⟩ hmin).symm
  have hsmall := hc p hp hy ha hz
  rw [he] at hsmall
  refine ⟨Z p,gap_mem hw hsmall,?_⟩
  rw [← he,affine_chart hy];exact hp

theorem near_located (w : Windows b) :
    ∃ η > 0, ∀ᶠ θ in 𝓝 Circuit.center, ∀ Γ,
      IsPeriodicOrbit (field θ) Γ → Near η Γ → Located w θ Γ := by
  let ε := min (b.top/2) (min (gap w.minus) (gap w.plus))
  have he : 0 < ε := lt_min (half_pos b.top_pos) (lt_min (gap_pos _) (gap_pos _))
  have ht : ε ≤ b.top/2 := min_le_left _ _
  have hm : ε ≤ gap w.minus := le_trans (min_le_right _ _) (min_le_left _ _)
  have hp : ε ≤ gap w.plus := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨η,hη,hc⟩ := close_chart b he
  obtain ⟨d,hd,hv⟩ := outside_visit b
  obtain ⟨a,ha,hf⟩ := enclosed_near
  refine ⟨min a (min η d),lt_min ha (lt_min hη hd),?_⟩
  filter_upwards [incoming_near b,hf] with θ g h Γ p q
  have hq := q.mono (min_le_right _ _)
  have H := hc Γ (hq.mono (min_le_left _ _))
  have hs := H.seed ht hp g p (hv Γ (hq.mono (min_le_right _ _)))
  exact ⟨p,hs,H.roof ht,H.window hm,h Γ (q.mono (min_le_left _ _))⟩

theorem canonical_count :
    ∃ η > 0, ∀ᶠ θ in 𝓝 Circuit.center, cycleMultiplicityIn (field θ) (Near η) ≤ 3 := by
  obtain ⟨_,w,_,hr⟩ := exists_ready
  obtain ⟨η,hη,hl⟩ := near_located w
  exact ⟨η,hη,(hr.and hl).mono fun _ h => located_bound h.1 h.2⟩

end I41.Capture
