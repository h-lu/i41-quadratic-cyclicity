module

public import I41.Count.Terminal
public import I41.Count.Calculus

@[expose] public section

/-! The constants at the two windows are independent of the flight
and of the derivatives of the closing map. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
open Circuit
set_option maxRecDepth 4096

variable {b : Block} {θ : Params} {w : Windows b} {r : ℝ → ℝ} {h e ρ : ℝ}

def Admissible (w : Windows b) := ∃ ε > 0, ∀ᶠ θ in 𝓝 Circuit.center, Sections w θ ε

lemma reference_admissible (b : Block) : Admissible (referenceWindows b) := sections_near b

structure Run.Pinned (u : Run) (ρ : ℝ) : Prop extends u.Valid where
  pos : 0 < ρ
  height : u.terminal ∈ Icc ρ 1
  den : u.D u.s.T ∈ Icc ρ 1

namespace Run.Pinned
variable {u : Run}

lemma small (p : u.Pinned ρ) : ρ ≤ 1 := p.height.1.trans p.height.2

lemma log_bound (p : u.Pinned ρ) {x : ℝ} (h : x ∈ Icc ρ 1) :
    |log x| ≤ -log ρ := by
  rw [abs_of_nonpos (log_nonpos (p.pos.le.trans h.1) h.2)]
  exact neg_le_neg (log_le_log p.pos h.1)

lemma correction (p : u.Pinned ρ) : |u.obs-u.M u.s.T| ≤ -3*log ρ := by
  have hz := p.log_bound p.height
  have hd := p.log_bound p.den
  have hb : |u.s.b| ≤ 1 := (p.ok.common.le.trans tiny_le).trans (by norm_num)
  have he : u.obs-u.M u.s.T =
      (log u.terminal+u.s.b*log u.terminal)-log (u.D u.s.T) := by
    unfold obs M terminal; ring
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul]
  nlinarith [abs_nonneg (log u.terminal)]

end Run.Pinned

lemma pinned_run (g : Regular b θ) (q : Shared b θ r h)
    (he : e = 1 ∨ e = -1) (hp : 0 < ρ)
    (hz : 2*ρ < (runAt b θ r e h).terminal)
    (hu : (runAt b θ r e h).terminal < b.top/2)
    (hd : 2*ρ < Circuit.D θ (e*b.δ) (runAt b θ r e h).terminal) :
    (runAt b θ r e h).Pinned ρ := by
  have hm : e*b.δ ∈ b.span := by
    rcases he with rfl|rfl
    · simpa using b.span_right
    · simpa using b.span_left
  have ht : b.top < 1 := by
    unfold Block.top
    nlinarith [b.δpos,b.κpos,b.small,b.κsmall]
  have hl := (g.normalized _ hm).ell
  have hl' : 0 < ell θ (e*b.δ) := by linarith [hl.1]
  have heq : (runAt b θ r e h).D (runAt b θ r e h).s.T =
      (runAt b θ r e h).terminal + M θ (e*b.δ)/ell θ (e*b.δ) := by
    change _ + A θ (axis θ e (side b θ e).T) = _
    rw [axis_end b θ he]; rfl
  refine ⟨(q _ he).valid,hp,⟨by linarith,by linarith⟩,?_⟩
  rw [heq]
  constructor
  · rw [← sub_le_iff_le_add', le_div_iff₀ hl']
    unfold Circuit.D at hd
    nlinarith [hl.2]
  · rw [← le_sub_iff_add_le',div_le_iff₀ hl']
    have hM := (abs_lt.mp (g.high _ hm).2).2
    nlinarith [hl.1]

lemma Shared.pinned (q : Shared b θ r h) (g : Regular b θ)
    (hh : h ∈ W w θ) (hp : 0 < ρ) (hs : Sections w θ (2*ρ)) :
    (runAt b θ r 1 h).Pinned ρ ∧ (runAt b θ r (-1) h).Pinned ρ := by
  obtain ⟨h₁,h₂⟩ := hs.1 h (Ioo_subset_Icc_self hh.2.1)
  obtain ⟨h₃,h₄⟩ := hs.2 _ (Ioo_subset_Icc_self hh.2.2)
  constructor
  · apply pinned_run g q (Or.inl rfl) hp <;> rw [(q.plus g hh).1]
    · exact h₁
    · exact hh.2.1.2.trans w.plus.hi_lt
    · simpa using h₂
  · apply pinned_run g q (Or.inr rfl) hp <;> rw [minus_terminal]
    · exact h₃
    · exact hh.2.2.2.trans w.minus.hi_lt
    · simpa using h₄

lemma normal_shared (p : h ∈ W w θ) (g : Regular b θ) :
    Shared b θ (normalWeight b θ) h := fun _ he => normal_deform p g he

end I41.Count
