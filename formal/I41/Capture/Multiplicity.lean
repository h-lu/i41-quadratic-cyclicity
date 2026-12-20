module

public import I41.Capture.FirstReturn

@[expose] public section

/-! Count orbit images by the true multiplicities of the return.
No bound on the number of orbits is needed in advance. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41.Capture
open Circuit I41.Finite I41.Count

variable {b : Block} {w : Windows b} {θ : Params} {Γ : Orbit} {B : ℝ → ℝ} {h : ℝ}

def order (b : Block) (θ : Params) (B : ℝ → ℝ) (h : ℝ) :=
  returnMultiplicity (shift (back b θ B) h)
def weight (b : Block) (θ : Params) (B : ℝ → ℝ) (h : ℝ) := (order b θ B h).toNat

lemma jets {m : ℕ} (hm : (m : ℕ∞) ≤ order b θ B h) : Jets (delta b θ B) h m := by
  intro j hj
  by_contra hn
  have he : (fun t => shift (back b θ B) h t-t) =
      fun t => -delta b θ B (h+t) := by
    funext t; simp only [shift,back,comp_apply,delta];ring
  have h₁ : iteratedDeriv j (fun t => shift (back b θ B) h t-t) 0 ≠ 0 := by
    rw [he,iteratedDeriv_fun_neg,iteratedDeriv_comp_const_add]
    simp only [add_zero]
    exact neg_ne_zero.mpr hn
  have hu : order b θ B h ≤ (j : ℕ∞) := sInf_le ⟨j,rfl,h₁⟩
  exact (ENat.natCast_lt_natCast.mpr hj).not_ge (hm.trans hu)

lemma weight_eq (r : Return w θ B) (hh : h ∈ W w θ) :
    (weight b θ B h : ℕ∞) = order b θ B h := by
  apply ENat.natCast_toNat
  intro he
  have hm : (↑(4:ℕ) : ℕ∞) ≤ order b θ B h := by rw [he];exact le_top
  exact (by decide : ¬ (4:ℕ) ≤ 3) (r.count.single hh (jets hm))

def sample (w : Windows b) (Γ : Orbit) : ℝ :=
  open Classical in if h : (Hits w Γ).Nonempty then h.choose else 0

namespace Located

lemma sample_hit (p : Located w θ Γ) : sample w Γ ∈ Hits w Γ := by
  rw [sample,dite_eq_left p.seed];exact p.seed.choose_spec

lemma in_W (p : Located w θ Γ) (r : Ready w θ B) : sample w Γ ∈ W w θ :=
  (p.passage r p.sample_hit).1

lemma weight_cast (p : Located w θ Γ) (r : Ready w θ B) :
    (weight b θ B (sample w Γ) : ℕ∞) = limitCycleMultiplicity (field θ) Γ :=
  (weight_eq (p.actual r) (p.in_W r)).trans (p.multiplicity r p.sample_hit).symm

lemma sample_weight (p : Located w θ Γ) (r : Ready w θ B) :
    1 ≤ weight b θ B (sample w Γ) ∧
      Jets (delta b θ B) (sample w Γ) (weight b θ B (sample w Γ)) := by
  refine ⟨ENat.natCast_le_natCast.mp ?_,jets (weight_eq (p.actual r) (p.in_W r)).le⟩
  rw [p.weight_cast r,Nat.cast_one]
  exact one_le_limitCycleMultiplicity p.periodic

lemma sample_inj {Δ : Orbit} (p : Located w θ Γ) (q : Located w θ Δ)
    (h : sample w Γ = sample w Δ) : Γ = Δ := by
  exact same_orbit p.periodic q.periodic p.sample_hit.2 (h.symm ▸ q.sample_hit.2)

end Located

theorem located_sum (r : Ready w θ B) (S : Finset Orbit)
    (hS : ∀ Γ ∈ S, Located w θ Γ) :
    (∑ Γ ∈ S, limitCycleMultiplicity (field θ) Γ) ≤ 3 := by
  classical
  rcases S.eq_empty_or_nonempty with h|⟨Γ,hΓ⟩
  · simp [h]
  have h₁ : ∀ z ∈ S.image (sample w), z ∈ W w θ := by
    intro z hz
    obtain ⟨Δ,hΔ,rfl⟩ := Finset.mem_image.mp hz
    exact (hS Δ hΔ).in_W r
  have h₂ : ∀ z ∈ S.image (sample w), 1 ≤ weight b θ B z ∧
      Jets (delta b θ B) z (weight b θ B z) := by
    intro z hz
    obtain ⟨Δ,hΔ,rfl⟩ := Finset.mem_image.mp hz
    exact (hS Δ hΔ).sample_weight r
  have hi : InjOn (sample w) (↑S : Set Orbit) :=
    fun Δ hΔ R hR he => (hS Δ hΔ).sample_inj (hS R hR) he
  have h := ((hS Γ hΓ).actual r).count _ _ h₁ h₂
  rw [Finset.sum_image hi] at h
  have hh := ENat.natCast_le_natCast.mpr h
  rw [Nat.cast_sum] at hh
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun Δ hΔ => ((hS Δ hΔ).weight_cast r).symm)) ?_
  simpa only [Nat.cast_ofNat] using hh

theorem located_bound (r : Ready w θ B) {P : Orbit → Prop}
    (hP : ∀ Γ, IsPeriodicOrbit (field θ) Γ → P Γ → Located w θ Γ) :
    cycleMultiplicityIn (field θ) P ≤ 3 :=
  iSup_le fun S => iSup_le fun hS =>
    located_sum r S fun Γ hΓ => hP _ (hS Γ hΓ).1.1 (hS Γ hΓ).2

end I41.Capture
