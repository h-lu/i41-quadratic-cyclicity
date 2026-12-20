module

public import I41.Count.Partial

@[expose] public section

/-! A scalar solution on each side with local dependence on h. This is
constructed from Through on the actual open return interval. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
open Circuit

namespace Arm

def den (s : Arm) (z : ℝ → ℝ) (t : ℝ) := z t + s.A t

structure Flight (s : Arm) (z : ℝ → ℝ) : Prop where
  ok : s.Ok
  z_cont : ContinuousOn z s.I
  z_pos : ∀ t ∈ s.I, 0 < z t
  positive : ∀ t ∈ s.I, 0 < s.den z t
  ode : ∀ t ∈ interior s.I,
    HasDerivAt z (s.k t*z t+s.f t*z t/s.den z t) t

variable {s : Arm} {z : ℝ → ℝ} {t : ℝ}

lemma Flight.D_cont (p : s.Flight z) : ContinuousOn (s.den z) s.I :=
  p.z_cont.add p.ok.A_cont

lemma Flight.D_deriv (p : s.Flight z) (ht : t ∈ interior s.I) :
    HasDerivAt (s.den z) (s.k t*s.den z t + s.f t*(z t/s.den z t+s.b)+s.j t) t := by
  apply ((p.ode _ ht).add (p.ok.A_deriv _ (interior_subset ht))).congr_deriv
  unfold den
  ring

lemma Flight.log_z (p : s.Flight z) (ht : t ∈ interior s.I) :
    HasDerivAt (fun t => log (z t)) (s.k t+s.f t/s.den z t) t := by
  have hz := p.z_pos _ (interior_subset ht)
  refine ((p.ode _ ht).log hz.ne').congr_deriv ?_
  field_simp

end Arm

def profile (Z : Family) (h : ℝ) (t : ℝ) := Z t h
def denom (s : Arm) (Z : Family) (t h : ℝ) := Z t h + s.A t

structure Slice (s : Arm) (Z : Family) (h : ℝ) : Prop where
  flight : s.Flight (profile Z h)
  smoothA : ∀ t ∈ s.I, ContDiffAt ℝ (⊤ : ℕ∞) s.A t
  joint : ∀ t ∈ s.I, Joint s.I Z t h
  increasing : ∀ t ∈ s.I, 0 < dh Z t h

variable {s : Arm} {Z : Family} {t h : ℝ} {b : Block} {θ : Params} {e : ℝ}

lemma Slice.jointD (p : Slice s Z h) (ht : t ∈ s.I) :
    Joint s.I (denom s Z) t h := (p.joint t ht).add (Joint.left (p.smoothA _ ht))
lemma Slice.pos (p : Slice s Z h) (ht : t ∈ s.I) : 0 < Z t h := p.flight.z_pos _ ht
lemma Slice.D_pos (p : Slice s Z h) (ht : t ∈ s.I) : 0 < denom s Z t h := p.flight.positive _ ht

def actual (b : Block) (θ : Params) (e : ℝ) (t h : ℝ) := height b θ (axis θ e t) h

lemma actual_joint (p : Through b θ h) (g : Regular b θ) (he : e = 1 ∨ e = -1)
    (ht : t ∈ (side b θ e).I) : Joint (side b θ e).I (actual b θ e) t h := by
  let i := fun x => b.index (axis θ e x)
  have hm : MapsTo i (side b θ e).I Lower.T := fun _ hx => b.index_mem (axis_mem g he hx)
  have hi : ContDiffAt ℝ (⊤ : ℕ∞) i t := by
    unfold i Block.index axis
    fun_prop (disch := have := b.δpos; positivity)
  exact (joint_path (p.graph g.toGood) (hm ht)).reparam hi hm

lemma actual_D (p : Through b θ h) (g : Regular b θ) (he : e = 1 ∨ e = -1)
    (ht : t ∈ (side b θ e).I) :
    0 < D θ (axis θ e t) (actual b θ e t h) := by
  have hd := (p.graph g.toGood).speed _ (b.index_mem (axis_mem g he ht))
  rw [Block.x_index] at hd
  exact hd

lemma actual_slice (p : Through b θ h) (g : Regular b θ) (he : e = 1 ∨ e = -1) :
    Slice (side b θ e) (actual b θ e) h := by
  have hm := fun t (ht : t ∈ (side b θ e).I) => axis_mem g he ht
  have hj := fun t (ht : t ∈ (side b θ e).I) => actual_joint p g he ht
  refine ⟨⟨side_ok g he,fun t ht => (hj _ ht).cont ht,?_,?_,?_⟩,?_,hj,?_⟩
  · intro t ht
    exact (p.graph g.toGood).positive _ (b.index_mem (hm t ht))
  · intro t ht
    have hl := g.ell_pos (hm t ht)
    have h₁ := actual_D p g he ht
    change 0 < actual b θ e t h + M θ (axis θ e t) / ell θ (axis θ e t)
    rw [← mul_lt_mul_iff_left₀ hl,zero_mul,add_mul,div_mul_cancel₀ _ hl.ne']
    simpa [D,add_comm,mul_comm] using h₁
  · intro t ht
    have hx := hm _ (interior_subset ht)
    have hv := (p.scalar g.toGood hx).comp t (axis_deriv θ e t).hasDerivWithinAt
      (fun x hx' => hm x hx')
    have hv' := hv.hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
    apply hv'.congr_deriv
    have hd := actual_D p g he (interior_subset ht)
    change actual b θ e t h * G θ (axis θ e t) (actual b θ e t h) /
      D θ (axis θ e t) (actual b θ e t h) * e = _
    rw [normalized (g.ell_pos hx).ne' hd.ne',← N_axis g he]
    change (k θ _*actual b θ e t h + N θ _*actual b θ e t h/
        (actual b θ e t h + A θ _))*e =
        e*k θ (axis θ e t)*actual b θ e t h+
          e*N θ (axis θ e t)*actual b θ e t h/(actual b θ e t h+A θ (axis θ e t))
    ring
  · intro t ht
    change ContDiffAt ℝ (⊤ : ℕ∞) (fun x => A θ (axis θ e x)) t
    have hn := (g.ell_pos (hm _ ht)).ne'
    unfold A M ell axis
    fun_prop (disch := exact hn)
  · intro t ht
    exact p.height_deriv_pos g.toGood (hm t ht)

lemma actual_near {w : Windows b} (p : h ∈ W w θ) (g : Regular b θ) (he : e = 1 ∨ e = -1) :
    ∀ᶠ u in 𝓝 h, Slice (side b θ e) (actual b θ e) u :=
  (eventually_mem_set.mpr ((W_open w g.toGood).mem_nhds p)).mono fun _ hx =>
    actual_slice hx.1 g he

def centralHeight (b : Block) (θ : Params) := height b θ (pivot θ)

lemma actual_start (b : Block) (θ : Params) (e : ℝ) :
    actual b θ e 0 = centralHeight b θ := by funext h; simp [actual,axis,centralHeight]

lemma actual_plus (p : Through b θ h) (g : Regular b θ) :
    actual b θ 1 (side b θ 1).T h = h := by
  rw [actual,axis_end _ _ (Or.inl rfl),one_mul,height,Block.index_right]
  exact (p.graph g.toGood).init

lemma actual_minus (b : Block) (θ : Params) :
    actual b θ (-1) (side b θ (-1)).T = exitHeight b θ := by
  funext h
  rw [actual,axis_end _ _ (Or.inr rfl),neg_one_mul,height,Block.index_left]
  rfl

end I41.Count
