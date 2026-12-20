module

public import I41.Count.Run

@[expose] public section

/-! Two common input normalizations. In the first, the initial logarithmic
variation equals one. The second removes the affine contribution to U
and its next variation exactly at the initial section. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
open Circuit
set_option maxRecDepth 4096

def weighted (Y q : ℝ → ℝ) (h : ℝ) := -q (Y h)*Y h/deriv Y h
def phase (a b y : ℝ) := (a-b*y/(1-b))/(a+y)
def normalWeight (b : Block) (θ : Params) := weighted (centralHeight b θ) (fun _ => 1)
def phaseWeight (b : Block) (θ : Params) :=
  weighted (centralHeight b θ) (phase (a θ) (lin θ))

variable {s : Arm} {Z : Family} {r Y q : ℝ → ℝ} {h : ℝ}

lemma weighted_smooth (hy : ContDiffAt ℝ (⊤ : ℕ∞) Y h) (hd : 0 < deriv Y h)
    (hq : ContDiffAt ℝ (⊤ : ℕ∞) q (Y h)) : ContDiffAt ℝ (⊤ : ℕ∞) (weighted Y q) h :=
  (((hq.comp h hy).neg).mul hy).div (hy.derivWithin (by simp)) hd.ne'

lemma weighted_negative (hy : 0 < Y h) (hd : 0 < deriv Y h) (hq : 0 < q (Y h)) :
    weighted Y q h < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hq) hy) hd

lemma Deform.weighted_J (p : Deform s Z (weighted Y q) h) (hz : Z 0 = Y) :
    J (weighted Y q) Z 0 h = q (Y h) := by
  have h₁ : 0 < Y h := hz ▸ p.slice.pos p.ok.zero
  have h₂ : 0 < deriv Y h := hz ▸ p.slice.increasing 0 p.ok.zero
  rw [p.J_eq p.ok.zero,dh,hz,weighted]
  field_simp

lemma Deform.init_moment (p : Deform s Z (weighted Y q) h) (hz : Z 0 = Y) :
    moment s Z (weighted Y q) 0 h = log (q (Y h))+log (Y h+s.a)-s.b*log (Y h) := by
  rw [moment,p.weighted_J hz,denom,p.ok.start,hz]

lemma Deform.init_phase_U (p : Deform s Z (weighted Y (phase s.a s.b)) h) (hz : Z 0 = Y) :
    U s Z (weighted Y (phase s.a s.b)) 0 h = 0 := by
  have hy : 0 < Y h := hz ▸ p.slice.pos p.ok.zero
  have hd : 0 < deriv Y h := hz ▸ p.slice.increasing 0 p.ok.zero
  have hD : 0 < Y h+s.a := by
    have he := p.slice.D_pos p.ok.zero
    rwa [denom,hz,p.ok.start] at he
  have hp : 0 < phase s.a s.b (Y h) := (p.weighted_J hz) ▸ p.J_pos p.ok.zero
  have hn : 0 < s.a-s.b*Y h/(1-s.b) :=
    (div_pos_iff_of_pos_right hD).mp (by simpa [phase,add_comm] using hp)
  have hb : 0 < 1-s.b := by linarith [le_abs_self s.b,p.ok.common,tiny_le]
  have heq : moment s Z (weighted Y (phase s.a s.b)) 0 =ᶠ[𝓝 h]
      fun x => log (s.a-s.b*Y x/(1-s.b))-s.b*log (Y x) := by
    filter_upwards [p.near] with x hx
    have hs : 0 < Y x+s.a := by
      have he := hx.slice.D_pos hx.ok.zero
      rwa [denom,hz,hx.ok.start] at he
    have hq : 0 < phase s.a s.b (Y x) := (hx.weighted_J hz) ▸ hx.J_pos hx.ok.zero
    have hm : 0 < s.a-s.b*Y x/(1-s.b) :=
      (div_pos_iff_of_pos_right hs).mp (by simpa [phase,add_comm] using hq)
    rw [hx.init_moment hz,phase,add_comm s.a,log_div hm.ne' hs.ne']
    ring
  have hy' := (differentiableAt_of_deriv_ne_zero hd.ne').hasDerivAt
  have he := (((((hy'.const_mul s.b).div_const (1-s.b)).const_sub s.a).log hn.ne').sub
    ((hy'.log hy.ne').const_mul s.b)).deriv
  rw [U,along,dh,heq.deriv_eq]
  erw [he]
  rw [weighted,phase,add_comm s.a]
  have hn' : 0 < s.a*(1-s.b)-s.b*Y h := by
    exact sub_pos.mpr ((div_lt_iff₀ hb).mp (sub_pos.mp hn))
  rw [show s.a-s.b*Y h/(1-s.b) = (s.a*(1-s.b)-s.b*Y h)/(1-s.b) by field_simp]
  field_simp
  ring

lemma Deform.init_phase_B (p : Deform s Z (weighted Y (phase s.a s.b)) h) (hz : Z 0 = Y) :
    B₁ s Z (weighted Y (phase s.a s.b)) 0 h = 0 := by
  have he : U s Z (weighted Y (phase s.a s.b)) 0 =ᶠ[𝓝 h] (fun _ => 0) :=
    p.near.mono fun _ hx => hx.init_phase_U hz
  rw [B₁,along,dh,he.deriv_eq,deriv_const',mul_zero]

variable {b : Block} {θ : Params} {e : ℝ} {w : Windows b}

lemma central_properties (p : Through b θ h) (g : Regular b θ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (centralHeight b θ) h ∧ 0 < centralHeight b θ h ∧
      0 < deriv (centralHeight b θ) h :=
  ⟨(p.graph g.toGood).smooth (b.index_mem g.pivot_mem),
   (p.graph g.toGood).positive _ (b.index_mem g.pivot_mem),
   p.height_deriv_pos g.toGood g.pivot_mem⟩

lemma actual_deform (p : h ∈ W w θ) (g : Regular b θ) (he : e = 1 ∨ e = -1)
    (hs : ∀ᶠ x in 𝓝 h, ContDiffAt ℝ (⊤ : ℕ∞) q (centralHeight b θ x) ∧
      0 < q (centralHeight b θ x)) :
    Deform (side b θ e) (actual b θ e) (weighted (centralHeight b θ) q) h := by
  filter_upwards [hs,actual_near p g he,(W_open w g.toGood).mem_nhds p] with x hx h₁ h₂
  obtain ⟨hy,hp,hd⟩ := central_properties h₂.1 g
  exact ⟨h₁,weighted_smooth hy hd hx.1,weighted_negative hp hd hx.2⟩

lemma normal_deform (p : h ∈ W w θ) (g : Regular b θ) (he : e = 1 ∨ e = -1) :
    Deform (side b θ e) (actual b θ e) (normalWeight b θ) h :=
  actual_deform p g he (Eventually.of_forall fun _ => ⟨contDiffAt_const,zero_lt_one⟩)

lemma phase_deform (p : h ∈ W w θ) (g : Regular b θ) (he : e = 1 ∨ e = -1)
    (hq : 0 < phase (a θ) (lin θ) (centralHeight b θ h)) :
    Deform (side b θ e) (actual b θ e) (phaseWeight b θ) h := by
  have hd : 0 < a θ+centralHeight b θ h := by
    have hx := (actual_slice p.1 g he).D_pos (side_ok g he).zero
    rw [denom,actual_start,(side_ok g he).start,add_comm] at hx
    exact hx
  obtain ⟨hy,_,_⟩ := central_properties p.1 g
  have hc : ContinuousAt (fun x => a θ+centralHeight b θ x) h :=
    continuousAt_const.add hy.continuousAt
  have hs : ∀ x, 0 < a θ+x → ContDiffAt ℝ (⊤ : ℕ∞) (phase (a θ) (lin θ)) x := by
    intro x hx
    exact (contDiffAt_const.sub ((contDiffAt_const.mul contDiffAt_id).div_const _)).div
      (contDiffAt_const.add contDiffAt_id) hx.ne'
  have hj := ((hs _ hd).continuousAt.comp hy.continuousAt).tendsto.eventually_const_lt hq
  apply actual_deform p g he
  filter_upwards [hc.tendsto.eventually_const_lt hd,hj] with x hx hy'
  exact ⟨hs _ hx,hy'⟩

end I41.Count
