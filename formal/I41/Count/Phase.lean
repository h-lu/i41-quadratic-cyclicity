module

public import I41.Count.End

@[expose] public section

/-! Realization of the phase estimates along a complete span between
two zeros, including the case of a repeated zero. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
open Circuit
set_option maxRecDepth 4096

variable {b : Block} {θ : Params} {w : Windows b} {B : ℝ → ℝ}
  {h e m y C β ρ i j : ℝ}

def phaseRun (b : Block) (θ : Params) (h e : ℝ) := runAt b θ (phaseWeight b θ) e h

structure Deep (b : Block) (θ : Params) (m y C β ρ : ℝ) : Prop where
  pos : 0 < ρ
  away : Away b θ y
  mpos : 0 < m
  width : reachFactor*m ≤ y
  scale : a θ = m^2
  pole : 0 ≤ d θ
  small_d : d θ ≤ y*m
  seed_bound : β ≤ slopeBound ρ (1/(seed/200))
  end_bound : β ≤ ρ*y^3/16
  budget : cost ρ C*y ≤ 1/10^32*b.δ^2

namespace Deep

lemma small (p : Deep b θ m y C β ρ) : y ≤ 1/100 :=
  p.away.small.trans (by linarith only [b.small])

lemma small_b (p : Deep b θ m y C β ρ) : |lin θ| ≤ y :=
  p.away.lin.trans (by linarith only [p.away.pos])

lemma seed_at (p : Deep b θ m y C β ρ) (q : Root w θ B C β ρ h) :
    centralHeight b θ h ≤ seed*m^2 := by
  have hd : d θ ≤ m/100 := by
    linarith only [p.small_d,mul_le_mul_of_nonneg_right p.small p.mpos.le]
  exact (q.closing.height_small q.reg q.input p.pos q.sections p.pole p.mpos hd p.scale
    seed_pos seed_small p.seed_bound q.vanishes).le

lemma phase_pos (p : Deep b θ m y C β ρ) (g : Regular b θ) (hh : h ∈ W w θ)
    (hz : centralHeight b θ h ≤ seed*m^2) :
    0 < phase (a θ) (lin θ) (centralHeight b θ h) := by
  have h₀ := (central_properties hh.1 g).2.1
  have ha := p.scale.symm ▸ sq_pos_of_pos p.mpos
  have hb : lin θ ≤ 1/100 := (le_abs_self _).trans (p.small_b.trans p.small)
  have h₁ := hz.trans ((mul_le_mul_of_nonneg_right seed_small (sq_nonneg m)).trans
    (by rw [one_mul,← p.scale] : 1*m^2 ≤ a θ))
  unfold phase
  refine div_pos (sub_pos.mpr ((div_lt_iff₀ (by linarith only [hb] : 0 < 1-lin θ)).mpr ?_))
    (add_pos ha h₀)
  linarith only [h₁,ha,mul_le_mul_of_nonneg_right hb h₀.le,mul_le_mul_of_nonneg_left hb ha.le]

lemma share (p : Deep b θ m y C β ρ) (g : Regular b θ) (hh : h ∈ W w θ)
    (hz : centralHeight b θ h ≤ seed*m^2) : Shared b θ (phaseWeight b θ) h :=
  fun _ he => phase_deform hh g he (p.phase_pos g hh hz)

lemma layer (p : Deep b θ m y C β ρ) (g : Regular b θ) (hh : h ∈ W w θ)
    (hz : centralHeight b θ h ≤ seed*m^2) (he : e=1 ∨ e = -1) :
    (phaseRun b θ h e).Layer m y := by
  have q := p.share g hh hz e he
  have hr := p.away.outer g p.pole he
  have hv : (phaseRun b θ h e).Valid := q.valid
  have heq : (phaseRun b θ h e).z 0 = centralHeight b θ h := runAt_initial _ _ _ _ _
  have hJ : (phaseRun b θ h e).J 0 = phase (a θ) (lin θ) (centralHeight b θ h) :=
    Deform.weighted_J (q:=phase (a θ) (lin θ)) q (actual_start _ _ _)
  have hq : Deform (side b θ e) (actual b θ e)
      (weighted (centralHeight b θ) (phase (side b θ e).a (side b θ e).b)) h := q
  refine ⟨hv,p.mpos,hr.mem,p.width,p.scale,p.pole,p.small_d,p.small_b,heq.le.trans hz,?_,
    hq.init_phase_U (actual_start b θ e),hq.init_phase_B (actual_start b θ e)⟩
  have hd : 0 < a θ+centralHeight b θ h :=
    add_pos (p.scale.symm ▸ sq_pos_of_pos p.mpos) (central_properties hh.1 g).2.1
  have hb : 0 < 1-lin θ := by linarith only [le_abs_self (lin θ),p.small_b,p.small]
  have h₀ := (central_properties hh.1 g).2.1
  rw [Run.fraction,hv.D_zero,Run.F,heq,hJ]
  change ((centralHeight b θ h+a θ)*(1-phase (a θ) (lin θ) (centralHeight b θ h))/
      centralHeight b θ h)*(1-lin θ) = 1
  rw [phase]
  field_simp
  ring

end Deep

namespace Deep

lemma z_outer (p : Deep b θ m y C β ρ) (q : Root w θ B C β ρ i)
    (he : e=1 ∨ e = -1) : level*y^2 ≤ (phaseRun b θ i e).z y := by
  have hz := p.seed_at q
  have v := p.layer q.reg q.input hz he
  have s := p.away.outer q.reg p.pole he
  apply v.z_outer (s.separation v.ok s.mem le_rfl)
  intro he'
  change e = 1 at he'
  subst e
  have sh := p.share q.reg q.input hz
  have vp : (phaseRun b θ i 1).Pinned ρ := (sh.pinned q.reg q.input p.pos q.sections).1
  have vm := p.layer q.reg q.input hz (Or.inr rfl)
  have hv : (phaseRun b θ i 1).J (phaseRun b θ i 1).s.T ≤ β/ρ :=
    q.tiny_end sh vm.J_initial
  have H := v.V_outer s rfl
  have h₁ := mul_le_mul_of_nonneg_right vp.den.2 (vp.Jpos _ vp.last).le
  have h₂ : β/ρ ≤ y^3/16 := by
    rw [div_le_iff₀ p.pos]; linarith only [p.end_bound]
  change (phaseRun b θ i 1).V y ≤ _
  unfold Run.V at H ⊢
  linarith only [H,h₁,hv,h₂]

lemma seed_span (p : Deep b θ m y C β ρ) (q : Root w θ B C β ρ j)
    (hh : h ∈ W w θ) (h₁ : h ≤ j) : centralHeight b θ h ≤ seed*m^2 :=
  ((height_strict q.reg.toGood q.reg.pivot_mem).monotoneOn hh.1 q.input.1 h₁).trans (p.seed_at q)

lemma hit_span (p : Deep b θ m y C β ρ) (q : Root w θ B C β ρ i)
    (r : Root w θ B C β ρ j) (ht : h ∈ Icc i j) (he : e=1 ∨ e = -1) :
    ∃ x, (phaseRun b θ h e).Hit m y x := by
  have hh := (W_interval w q.reg.toGood).out q.input r.input ht
  have v := p.layer q.reg hh (p.seed_span r hh ht.2) he
  apply v.hit
  refine (p.z_outer q he).trans ?_
  have hm := axis_mem q.reg he (p.away.outer q.reg p.pole he).mem
  exact (height_strict q.reg.toGood hm).monotoneOn q.input.1 hh.1 ht.1

lemma budget_side (p : Deep b θ m y C β ρ) (g : Regular b θ) (he : e=1 ∨ e = -1) :
    cost ρ C*y ≤ 1/10^30*(side b θ e).T^2 := by
  have h₀ := pow_le_pow_left₀ (half_pos b.δpos).le (side_length g he).1.le 2
  linarith only [h₀,p.budget,sq_nonneg b.δ]

theorem curvature (p : Deep b θ m y C β ρ) (q : Root w θ B C β ρ i)
    (r : Root w θ B C β ρ j) (ht : h ∈ Icc i j) :
    DifferentiableAt ℝ (phaseWeight b θ) h ∧
    scaleDeriv (phaseWeight b θ) (scaleDeriv (phaseWeight b θ) (logSlope b θ B)) h < 0 := by
  have hh := (W_interval w q.reg.toGood).out q.input r.input ht
  have sh := p.share q.reg hh (p.seed_span r hh ht.2)
  refine ⟨((sh _ (Or.inl rfl)).smooth.differentiableAt (by simp)),?_⟩
  rw [q.closing.scale_second q.reg hh sh]
  obtain ⟨x,hx⟩ := p.hit_span q r ht (Or.inl rfl)
  obtain ⟨z,hz⟩ := p.hit_span q r ht (Or.inr rfl)
  obtain ⟨hp,hm⟩ := sh.pinned q.reg hh p.pos q.sections
  have hb := q.closing.distortion _ (Ioo_subset_Icc_self hh.2.2)
  have h₁ : |deriv (logD B) (phaseRun b θ h (-1)).terminal| ≤ |C| := by
    rw [show (phaseRun b θ h (-1)).terminal = exitHeight b θ h from minus_terminal _ _ _ _]
    linarith only [hb,abs_nonneg (deriv (deriv (logD B)) (exitHeight b θ h)),le_abs_self C]
  have h₂ : |deriv (deriv (logD B)) (phaseRun b θ h (-1)).terminal| ≤ |C| := by
    rw [show (phaseRun b θ h (-1)).terminal = exitHeight b θ h from minus_terminal _ _ _ _]
    linarith only [hb,abs_nonneg (deriv (logD B) (exitHeight b θ h)),le_abs_self C]
  have h₀ : |(0:ℝ)| ≤ |C| := by rw [abs_zero];exact abs_nonneg C
  have H₁ := hx.end_sign hp h₀ h₀ (p.budget_side q.reg (Or.inl rfl))
  have H₂ := hz.end_sign hm h₁ h₂ (p.budget_side q.reg (Or.inr rfl))
  rw [show (phaseRun b θ h 1).s.e = 1 from rfl,one_mul,Run.response,zero_mul,zero_mul,
    zero_mul,add_zero,sub_zero] at H₁
  rw [show (phaseRun b θ h (-1)).s.e = -1 from rfl,neg_one_mul] at H₂
  exact sub_neg.mpr ((neg_pos.mp H₂).trans H₁)

theorem count (p : Deep b θ m y C β ρ) (g : Regular b θ) (hs : Sections w θ (2*ρ))
    (cl : Closing w.minus.big C β B) :
    AtMost (W w θ) (logSlope b θ B) 2 := by
  apply two_of_curvature (r := phaseWeight b θ) (W_interval w g.toGood)
    (fun _ hh => cl.log_smooth g.toGood hh)
  intro i hi hi' j hj hj' _ h ht
  have H := p.curvature (B:=B) (w:=w) ⟨g,hi,cl,p.pos,hs,hi'⟩ ⟨g,hj,cl,p.pos,hs,hj'⟩ ht
  exact ⟨H.1,right_ne_zero_of_mul H.2.ne⟩

end Deep

end I41.Count
