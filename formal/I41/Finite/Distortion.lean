module

public import I41.Finite.Inverse

@[expose] public section

/-! Composition bounds for derivatives and two logarithmic derivatives.
The regular factors reverse their respective transverse orientations.
Real.log of a negative slope has the same derivative as log of its modulus. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41.Finite
open Circuit I41.Count

structure Control (f : ℝ → ℝ) (x M : ℝ) : Prop where
  smooth : ContDiffAt ℝ 3 f x
  nz : deriv f x ≠ 0
  first : |deriv f x| ≤ M
  U : |deriv (logD f) x| ≤ M
  V : |deriv (deriv (logD f)) x| ≤ M

def combine (M N : ℝ) := M*N+2*M*N^2+N

namespace Control
variable {f g : ℝ → ℝ} {x M N : ℝ}

lemma pos (p : Control f x M) : 0 < M := (abs_pos.mpr p.nz).trans_le p.first
lemma hd (p : Control f x M) : DifferentiableAt ℝ f x := p.smooth.differentiableAt (by norm_num)
lemma deriv_cd (p : Control f x M) : ContDiffAt ℝ 2 (deriv f) x := p.smooth.derivWithin (by norm_num)
lemma log_cd (p : Control f x M) : ContDiffAt ℝ 2 (logD f) x := p.deriv_cd.log p.nz
lemma log_d (p : Control f x M) : DifferentiableAt ℝ (logD f) x := p.log_cd.differentiableAt (by norm_num)
lemma U_d (p : Control f x M) : DifferentiableAt ℝ (deriv (logD f)) x :=
  (p.log_cd.derivWithin (m:=1) (by norm_num)).differentiableAt one_ne_zero

lemma second (p : Control f x M) : |deriv (deriv f) x| ≤ M^2 := by
  have h : deriv (logD f) x = deriv (deriv f) x / deriv f x :=
    ((p.deriv_cd.differentiableAt (by norm_num)).hasDerivAt.log p.nz).deriv
  have he := (eq_div_iff p.nz).mp h
  rw [← he,abs_mul,sq]
  exact mul_le_mul p.U p.first (abs_nonneg _) p.pos.le

lemma near (p : Control f x M) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 f y ∧ deriv f y ≠ 0 :=
  (p.smooth.eventually (by simp)).and (p.deriv_cd.continuousAt.eventually_ne p.nz)

lemma chain (p : Control f (g x) M) (q : Control g x N) :
    deriv (f ∘ g) x = deriv f (g x)*deriv g x :=
  (p.hd.hasDerivAt.comp x q.hd.hasDerivAt).deriv

lemma chain_log (p : Control f (g x) M) (q : Control g x N) :
    logD (f ∘ g) =ᶠ[𝓝 x] fun y => logD f (g y)+logD g y := by
  filter_upwards [q.near,q.hd.continuousAt.tendsto.eventually p.near] with y hy hf
  have h := ((hf.1.differentiableAt (by norm_num)).hasDerivAt.comp y
    (hy.1.differentiableAt (by norm_num)).hasDerivAt).deriv
  exact (congrArg log h).trans (Real.log_mul hf.2 hy.2)

lemma chain_U (p : Control f (g x) M) (q : Control g x N) :
    deriv (logD (f ∘ g)) =ᶠ[𝓝 x] fun y => deriv (logD f) (g y)*deriv g y+deriv (logD g) y := by
  apply (p.chain_log q).deriv.trans
  filter_upwards [q.near,q.log_cd.eventually (by simp),
    q.hd.continuousAt.tendsto.eventually (p.log_cd.eventually (by simp))] with y hy hg hf
  exact (((hf.differentiableAt (by norm_num)).hasDerivAt.comp y
    (hy.1.differentiableAt (by norm_num)).hasDerivAt).add
    (hg.differentiableAt (by norm_num)).hasDerivAt).deriv

lemma chain_V (p : Control f (g x) M) (q : Control g x N) :
    deriv (deriv (logD (f ∘ g))) x =
      (deriv (deriv (logD f)) (g x)*deriv g x)*deriv g x+
      deriv (logD f) (g x)*deriv (deriv g) x+deriv (deriv (logD g)) x :=
  (p.chain_U q).deriv_eq.trans
    ((((p.U_d.hasDerivAt.comp x q.hd.hasDerivAt).mul
      (q.deriv_cd.differentiableAt (by norm_num)).hasDerivAt).add q.U_d.hasDerivAt).deriv)

theorem comp (p : Control f (g x) M) (q : Control g x N) :
    Control (f ∘ g) x (combine M N) := by
  have hM := p.pos
  have hN := q.pos
  have h₁ : M*N+N ≤ combine M N := by unfold combine;nlinarith only [mul_pos hM (sq_pos_of_pos hN)]
  have h₂ : M*N^2+M*N^2+N ≤ combine M N := by unfold combine;linarith only [mul_pos hM hN]
  refine ⟨p.smooth.comp _ q.smooth,by rw [p.chain q];exact mul_ne_zero p.nz q.nz,?_,?_,?_⟩
  · rw [p.chain q,abs_mul]
    exact (mul_le_mul p.first q.first (abs_nonneg _) hM.le).trans ((le_add_of_nonneg_right hN.le).trans h₁)
  · rw [(p.chain_U q).eq_of_nhds]
    refine (abs_add_le _ _).trans (le_trans ?_ h₁)
    rw [abs_mul]
    exact add_le_add (mul_le_mul p.U q.first (abs_nonneg _) hM.le) q.U
  · rw [p.chain_V q]
    refine (abs_add_le _ _).trans (le_trans (add_le_add ((abs_add_le _ _).trans ?_) q.V) h₂)
    rw [abs_mul,abs_mul,abs_mul,mul_assoc _ |deriv g x|,← sq]
    exact add_le_add (mul_le_mul p.V (pow_le_pow_left₀ (abs_nonneg _) q.first 2)
      (sq_nonneg _) hM.le) (mul_le_mul p.U q.second (abs_nonneg _) hM.le)

end Control

def logFamily (F : Transfer) (θ : Params) := logD (F θ)
def norm3 (F : Transfer) (q : Params × ℝ) :=
  |uncurry (pd F) q|+|uncurry (pd (logFamily F)) q|+|uncurry (pd (pd (logFamily F))) q|

lemma Turn.bounded {F : Transfer} {x y : ℝ} (p : Turn F x y) :
    ∃ M > 0, ∀ᶠ q : Params × ℝ in 𝓝 (center,x), Control (F q.1) q.2 M ∧ deriv (F q.1) q.2 < 0 := by
  have h₁ := pd_smooth p.smooth
  have h₂ : ContDiffAt ℝ (⊤ : ℕ∞) (uncurry (logFamily F)) (center,x) := h₁.log p.neg.ne
  have h₃ := pd_smooth h₂
  have h₄ := pd_smooth h₃
  have hc : ContinuousAt (norm3 F) (center,x) :=
    (h₁.continuousAt.abs.add h₃.continuousAt.abs).add h₄.continuousAt.abs
  let M := norm3 F (center,x)+1
  have hm : 0 < M := by unfold M norm3;positivity
  have hs : ContDiffAt ℝ 3 (uncurry F) (center,x) := p.smooth.of_le (by simp)
  refine ⟨M,hm,?_⟩
  filter_upwards [hs.eventually (by simp),hc.tendsto.eventually_lt_const (lt_add_one _),
    h₁.continuousAt.tendsto.eventually_lt_const p.neg] with q hq hN hneg
  have h : |deriv (F q.1) q.2|+|deriv (logD (F q.1)) q.2|+
      |deriv (deriv (logD (F q.1))) q.2| < M := hN
  have hi : ContDiffAt ℝ 3 (fun t => (q.1,t)) q.2 := by fun_prop
  refine ⟨⟨hq.comp q.2 (f:=fun t => (q.1,t)) hi,hneg.ne,?_,?_,?_⟩,hneg⟩ <;>
    linarith only [h,abs_nonneg (deriv (F q.1) q.2),abs_nonneg (deriv (logD (F q.1)) q.2),
      abs_nonneg (deriv (deriv (logD (F q.1))) q.2)]

def constant := 1+258*(1/target)+80000*(1/target)^2

lemma core_control {θ : Params} {h : ℝ} (s : Stable θ) (p : (neck θ).Passage h) :
    Control (neck θ).exit h constant := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := p.estimates Lower.zero_T
  have ht := target_pos
  have he : target < (neck θ).a 0 := s.entrance
  have ha := ht.trans he
  have hi := one_div_le_one_div_of_le ht he.le
  rw [div_self ha.ne'] at h₃
  have hv := pow_le_pow_left₀ (one_div_pos.mpr ha).le hi 2
  refine ⟨h₁.of_le (by simp),h₂.ne',?_,?_,?_⟩
  · rw [abs_of_pos h₂]
    unfold constant
    linarith only [h₃,one_div_pos.mpr ht,sq_nonneg (1/target)]
  · unfold constant
    linarith only [h₄,hi,sq_nonneg (1/target)]
  · unfold constant
    linarith only [h₅,hv,one_div_pos.mpr ht]

end I41.Finite
