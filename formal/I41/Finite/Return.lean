module

public import I41.Finite.Windows

@[expose] public section

/-! The finite and infinite pieces give actual first intersections on
the full through interval. Nothing is asserted beyond that interval. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41.Finite
open Circuit I41.Count

variable {b : Block} {w : Windows b} {θ : Params} {B : ℝ → ℝ} {h : ℝ}

def back (b : Block) (θ : Params) (B : ℝ → ℝ) := B ∘ exitHeight b θ

structure Return (w : Windows b) (θ : Params) (B : ℝ → ℝ) : Prop where
  good : Good b θ
  high : ∀ z ∈ w.plus.big, affine b.δ z ∈ ray b
  closing : ∃ C β, Complete w θ C β B
  slopes : AtMost (W w θ) (logSlope b θ B) 2
  count : AtMost (W w θ) (delta b θ B) 3

structure Ready (w : Windows b) (θ : Params) (B : ℝ → ℝ) : Prop where
  good : Good b θ
  stable : Stable θ
  enter : ∀ z ∈ w.minus.big, ∃ u ∈ (neck θ).input,
    Traverse (field θ) (ray b) (affine (-b.δ) z) (point θ (-rad) u)
  passing : (neck θ).Passing → Return w θ B

theorem prepare (hb : Small b) (p : Marks w) :
    ∃ F : Transfer, ∀ᶠ θ in 𝓝 center, Ready w θ (F θ) := by
  obtain ⟨F,C,hF⟩ := p.finite_passage
  obtain ⟨β,hβ,H⟩ := full_count hb p.adm C
  obtain ⟨M,_,hA⟩ := p.approach
  refine ⟨F,?_⟩
  filter_upwards [good_near b,stable_near,hA,hF β hβ,H] with θ g s ha hf h
  refine ⟨g,s,fun z hz => ⟨_,(ha z hz).2.2⟩,fun hp => ?_⟩
  obtain ⟨h₁,h₂⟩ := h β le_rfl _ (hf hp).closing
  exact ⟨g,p.high,⟨C,β,hf hp⟩,h₁,h₂⟩

theorem exists_ready : ∃ (b : Block) (w : Windows b) (F : Transfer),
    ∀ᶠ θ in 𝓝 center, Ready w θ (F θ) := by
  obtain ⟨b,hb⟩ := exists_small
  obtain ⟨w,hw⟩ := marks b
  exact ⟨b,w,prepare hb hw⟩

namespace Return
lemma smooth (p : Return w θ B) (hh : h ∈ W w θ) : ContDiffAt ℝ 3 (back b θ B) h := by
  obtain ⟨_,_,q⟩ := p.closing
  exact (q.closing.at_exit hh).1.comp _ ((hh.1.exit_smooth p.good).of_le (by simp))

lemma image (p : Return w θ B) (hh : h ∈ W w θ) : back b θ B h ∈ interior w.plus.core := by
  obtain ⟨_,_,q⟩ := p.closing
  exact q.hits _ (Ioo_subset_Icc_self hh.2.2)

lemma starts (p : Return w θ B) (hh : h ∈ W w θ) : affine b.δ h ∈ ray b :=
  p.high _ (Ioo_subset_Icc_self hh.2.1)

lemma ends (p : Return w θ B) (hh : h ∈ W w θ) :
    affine b.δ (back b θ B h) ∈ ray b :=
  p.high _ (Ioo_subset_Icc_self (w.plus.core_sub (interior_subset (p.image hh))))

lemma strict (p : Return w θ B) : StrictMonoOn (back b θ B) (W w θ) := by
  obtain ⟨_,_,q⟩ := p.closing
  obtain ⟨U,_,hs,hc⟩ := q.closing.smooth
  have hm : StrictMonoOn B w.minus.big := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.continuousOn.mono hs) ?_
    exact fun _ hx => (q.closing.slope _ (interior_subset hx)).1
  exact fun _ hx _ hy hxy => hm (Ioo_subset_Icc_self hx.2.2) (Ioo_subset_Icc_self hy.2.2)
    (exit_strict p.good hx.1 hy.1 hxy)

theorem traverse (p : Return w θ B) (hh : h ∈ W w θ) :
    Traverse (field θ) (ray b) (affine b.δ h) (affine b.δ (back b θ B h)) := by
  obtain ⟨_,_,q⟩ := p.closing
  exact (traverse_infinity hh.1 p.good).trans (q.goes _ (Ioo_subset_Icc_self hh.2.2))
    (affine_away b (w.minus.lo_pos.trans hh.2.2.1))

end Return

end I41.Finite
