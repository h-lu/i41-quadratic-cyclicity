module

public import I41.Count.Weights

@[expose] public section

/-! Terminal identities at the original right and left windows, including
the derivatives of the smooth closing map. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
open Circuit

def runAt (b : Block) (θ : Params) (r : ℝ → ℝ) (e h : ℝ) :=
  record (side b θ e) (actual b θ e) r h

def Run.terminal (u : Run) := u.z u.s.T
def Run.gain (u : Run) := u.z u.s.T*u.J u.s.T
def Run.obs (u : Run) := log (u.z u.s.T)+log (u.J u.s.T)
def Run.first (u : Run) := u.K u.s.T
def Run.second (u : Run) := u.K₁ u.s.T

def Run.closedFirst (u : Run) (B : ℝ → ℝ) :=
  u.first - deriv (logD B) u.terminal * u.gain
def Run.closedSecond (u : Run) (B : ℝ → ℝ) :=
  u.second+deriv (deriv (logD B)) u.terminal*u.gain^2-
    deriv (logD B) u.terminal*u.gain*u.first

variable {s : Arm} {Z : Family} {r : ℝ → ℝ} {h : ℝ} {B : ℝ → ℝ}
  {b : Block} {θ : Params} {e : ℝ} {w : Windows b} {C β : ℝ}

lemma Deform.end_obs (p : Deform s Z r h) :
    HasDerivAt (fun x => (record s Z r x).obs) ((record s Z r h).first/r h) h :=
  p.log_variation p.ok.last

lemma Deform.end_first (p : Deform s Z r h) :
    HasDerivAt (fun x => (record s Z r x).first) ((record s Z r h).second/r h) h := by
  apply (p.K_h p.ok.last).congr_deriv
  exact congrArg (fun a => a/r h) (p.record_K₁ p.ok.last).symm

lemma Deform.end_gain (p : Deform s Z r h) :
    HasDerivAt (fun x => (record s Z r x).gain)
      ((record s Z r h).gain*(record s Z r h).first/r h) h := by
  apply ((p.z_h p.ok.last).mul (p.J_h p.ok.last)).congr_deriv
  rw [p.K_eq p.ok.last]
  change _ = Z s.T h*J r Z s.T h*K s Z r s.T h/r h
  ring

lemma Deform.end_value (p : Deform s Z r h) :
    HasDerivAt (fun x => (record s Z r x).terminal) (-(record s Z r h).gain/r h) h :=
  p.z_h p.ok.last

lemma Deform.end_closed (p : Deform s Z r h)
    (hc : ContDiffAt ℝ 2 (logD B) (record s Z r h).terminal) :
    HasDerivAt (fun x => (record s Z r x).closedFirst B)
      ((record s Z r h).closedSecond B/r h) h := by
  have hd := ((hc.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  refine (p.end_first.sub ((hd.comp h p.end_value).mul p.end_gain)).congr_deriv ?_
  simp only [comp_apply,Run.closedSecond,Run.terminal,record,profile]
  ring

lemma runAt_initial (b : Block) (θ : Params) (r : ℝ → ℝ) (e h : ℝ) :
    (runAt b θ r e h).z 0 = centralHeight b θ h := by
  change actual b θ e 0 h = _
  rw [actual_start]

lemma runAt_initial_M (b : Block) (θ : Params) (r : ℝ → ℝ) (h : ℝ) :
    (runAt b θ r (-1) h).M 0 = (runAt b θ r 1 h).M 0 := by
  simp only [Run.M,Run.D,Arm.den,runAt_initial]
  change log (J r (actual b θ (-1)) 0 h)+log (centralHeight b θ h+A θ (axis θ (-1) 0))
      -lin θ*log (centralHeight b θ h) =
    log (J r (actual b θ 1) 0 h)+log (centralHeight b θ h+A θ (axis θ 1 0))
      -lin θ*log (centralHeight b θ h)
  simp [J,along,dh,actual_start,axis]

lemma runAt_initial_U (b : Block) (θ : Params) (r : ℝ → ℝ) (h : ℝ) :
    (runAt b θ r (-1) h).U 0 = (runAt b θ r 1 h).U 0 := by
  have he : moment (side b θ (-1)) (actual b θ (-1)) r 0 =
      moment (side b θ 1) (actual b θ 1) r 0 :=
    funext (runAt_initial_M b θ r)
  change U _ _ _ 0 h = U _ _ _ 0 h
  rw [U,U,along,along,dh,dh,he]
  rfl

def Shared (b : Block) (θ : Params) (r : ℝ → ℝ) (h : ℝ) :=
  ∀ e, e = 1 ∨ e = -1 → Deform (side b θ e) (actual b θ e) r h

lemma Shared.near (p : Shared b θ r h) : ∀ᶠ x in 𝓝 h, Shared b θ r x := by
  filter_upwards [(p 1 (Or.inl rfl)).near,(p (-1) (Or.inr rfl)).near] with x h₁ h₂
  rintro _ (rfl|rfl)
  · exact h₁
  · exact h₂

lemma Shared.negative (p : Shared b θ r h) : r h < 0 := (p _ (Or.inl rfl)).neg

lemma Shared.pair (p : Shared b θ r h) :
    (runAt b θ r 1 h).Valid ∧ (runAt b θ r (-1) h).Valid :=
  ⟨(p _ (Or.inl rfl)).valid,(p _ (Or.inr rfl)).valid⟩

lemma Shared.plus (p : Shared b θ r h) (g : Regular b θ) (hh : h ∈ W w θ) :
    (runAt b θ r 1 h).terminal = h ∧ (runAt b θ r 1 h).gain = -r h := by
  have q := p 1 (Or.inl rfl)
  have he : actual b θ 1 (side b θ 1).T =ᶠ[𝓝 h] id :=
    (eventually_mem_set.mpr ((W_open w g.toGood).mem_nhds hh)).mono fun _ hx =>
      actual_plus hx.1 g
  have hd : deriv (actual b θ 1 (side b θ 1).T) h = 1 := he.deriv_eq.trans (hasDerivAt_id h).deriv
  refine ⟨he.eq_of_nhds,?_⟩
  change actual b θ 1 (side b θ 1).T h * J r (actual b θ 1) (side b θ 1).T h = _
  rw [q.J_eq q.ok.last,dh,hd,mul_one,mul_div_cancel₀ _ (q.slice.pos q.ok.last).ne']

lemma minus_terminal (b : Block) (θ : Params) (r : ℝ → ℝ) (h : ℝ) :
    (runAt b θ r (-1) h).terminal = exitHeight b θ h := congrFun (actual_minus b θ) h

lemma Shared.minus (p : Shared b θ r h) :
    (runAt b θ r (-1) h).gain = -r h * deriv (exitHeight b θ) h := by
  have q := p (-1) (Or.inr rfl)
  change actual b θ (-1) (side b θ (-1)).T h * J r (actual b θ (-1)) (side b θ (-1)).T h = _
  rw [q.J_eq q.ok.last,dh,mul_div_cancel₀ _ (q.slice.pos q.ok.last).ne',actual_minus]

lemma Run.Valid.obs_eq {u : Run} (p : u.Valid) : u.obs = log u.gain :=
  (log_mul (p.zpos p.last).ne' (p.Jpos _ p.last).ne').symm

lemma Shared.log_exit (p : Shared b θ r h) (g : Regular b θ) (hh : h ∈ W w θ) :
    log (deriv (exitHeight b θ) h) = (runAt b θ r (-1) h).obs-(runAt b θ r 1 h).obs := by
  rw [p.pair.1.obs_eq,p.pair.2.obs_eq,(p.plus g hh).2,p.minus,
    log_mul (neg_pos.mpr p.negative).ne' (hh.1.exit_deriv_pos g.toGood).ne']
  ring

lemma Closing.smooth_logD (p : Closing w.minus.big C β B) (hh : h ∈ W w θ) :
    ContDiffAt ℝ 2 (logD B) (exitHeight b θ h) :=
  ((p.at_exit hh).1.derivWithin (by norm_num)).log (p.at_exit hh).2.1.ne'

lemma Closing.log_eq (p : Closing w.minus.big C β B) (g : Regular b θ)
    (hh : h ∈ W w θ) (q : Shared b θ r h) :
    logSlope b θ B h = logD B (runAt b θ r (-1) h).terminal +
      ((runAt b θ r (-1) h).obs-(runAt b θ r 1 h).obs) := by
  rw [logSlope,log_mul (p.at_exit hh).2.1.ne' (hh.1.exit_deriv_pos g.toGood).ne',
    minus_terminal,q.log_exit g hh]
  rfl

def scaleDeriv (r f : ℝ → ℝ) (x : ℝ) := r x * deriv f x

set_option maxHeartbeats 800000 in
lemma Closing.scale_first (p : Closing w.minus.big C β B) (g : Regular b θ)
    (hh : h ∈ W w θ) (q : Shared b θ r h) :
    scaleDeriv r (logSlope b θ B) h =
      (runAt b θ r (-1) h).closedFirst B-(runAt b θ r 1 h).first := by
  have he : logSlope b θ B =ᶠ[𝓝 h] (fun x => logD B (runAt b θ r (-1) x).terminal +
      ((runAt b θ r (-1) x).obs-(runAt b θ r 1 x).obs)) := by
    filter_upwards [(W_open w g.toGood).mem_nhds hh,q.near] with x hx hq
    exact p.log_eq g hx hq
  have hm := q (-1) (Or.inr rfl)
  have hp := q 1 (Or.inl rfl)
  have hc : ContDiffAt ℝ 2 (logD B) (runAt b θ r (-1) h).terminal :=
    (minus_terminal b θ r h).symm ▸ p.smooth_logD hh
  have hd := (((hc.differentiableAt (by norm_num)).hasDerivAt.comp h hm.end_value).add
    (hm.end_obs.sub hp.end_obs)).congr_of_eventuallyEq he
  have hr := q.negative.ne
  rw [scaleDeriv,hd.deriv,Run.closedFirst]
  unfold runAt
  field_simp
  ring

lemma Closing.scale_second (p : Closing w.minus.big C β B) (g : Regular b θ)
    (hh : h ∈ W w θ) (q : Shared b θ r h) :
    scaleDeriv r (scaleDeriv r (logSlope b θ B)) h =
      (runAt b θ r (-1) h).closedSecond B-(runAt b θ r 1 h).second := by
  have he : scaleDeriv r (logSlope b θ B) =ᶠ[𝓝 h] (fun x =>
      (runAt b θ r (-1) x).closedFirst B-(runAt b θ r 1 x).first) := by
    filter_upwards [(W_open w g.toGood).mem_nhds hh,q.near] with x hx hq
    exact p.scale_first g hx hq
  have hm := q (-1) (Or.inr rfl)
  have hp := q 1 (Or.inl rfl)
  have hc : ContDiffAt ℝ 2 (logD B) (runAt b θ r (-1) h).terminal :=
    (minus_terminal b θ r h).symm ▸ p.smooth_logD hh
  have hd := ((hm.end_closed hc).sub hp.end_first).congr_of_eventuallyEq he
  have hr := q.negative.ne
  rw [scaleDeriv,hd.deriv]
  unfold runAt
  field_simp

lemma Closing.large_gain (p : Closing w.minus.big C β B) (g : Regular b θ)
    (hh : h ∈ W w θ) (q : Shared b θ r h) (hz : logSlope b θ B h = 0) :
    (runAt b θ r 1 h).gain ≤ β*(runAt b θ r (-1) h).gain := by
  rw [(q.plus g hh).2,q.minus]
  simpa only [mul_one,mul_left_comm] using
    mul_le_mul_of_nonneg_left (p.slope_large g.toGood hh hz) (neg_pos.mpr q.negative).le

end I41.Count
