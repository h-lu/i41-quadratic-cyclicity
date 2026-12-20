module

public import I41.Count.Saturation
public import I41.Count.Proposition

@[expose] public section

/-! A second formulation of the weighted Rolle bounds. The first
nonzero derivative exists at every zero. The sum over the entire zero
set uses extended natural numbers, so an infinite order cannot vanish
when the orders are added. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
open Circuit

def zeroOrder (f : ℝ → ℝ) (x : ℝ) : ℕ∞ :=
  sInf {v : ℕ∞ | ∃ j : ℕ, (j : ℕ∞) = v ∧ iteratedDeriv j f x ≠ 0}

structure SumOfOrders (S : Set ℝ) (f : ℝ → ℝ) (n : ℕ) : Prop where
  finite : (roots S f).Finite
  bound : ∑ x ∈ finite.toFinset, zeroOrder f x ≤ (n : ℕ∞)

variable {S : Set ℝ} {f : ℝ → ℝ} {x : ℝ} {n m : ℕ}

theorem jets_iff_order : Jets f x m ↔ (m : ℕ∞) ≤ zeroOrder f x := by
  constructor
  · intro h
    apply le_sInf
    rintro _ ⟨j,rfl,hj⟩
    exact ENat.natCast_le_natCast.mpr (le_of_not_gt fun hlt => hj (h j hlt))
  · intro h j hj
    by_contra hn
    have hk : zeroOrder f x ≤ (j : ℕ∞) := sInf_le ⟨j,rfl,hn⟩
    exact (ENat.natCast_lt_natCast.mpr hj).not_ge (h.trans hk)

lemma one_le_order : 1 ≤ zeroOrder f x ↔ f x = 0 := by
  change ((1:ℕ) : ℕ∞) ≤ _ ↔ _
  rw [← jets_iff_order]
  exact ⟨fun h => by simpa using h 0 (by decide),fun h j hj => by
    rw [Nat.lt_one_iff.mp hj,iteratedDeriv_zero]; exact h⟩

lemma AtMost.cast_order (p : AtMost S f n) (hx : x ∈ S) :
    ((zeroOrder f x).toNat : ℕ∞) = zeroOrder f x := by
  apply ENat.natCast_toNat
  intro h
  have hm : (↑(n+1 : ℕ) : ℕ∞) ≤ zeroOrder f x := h.symm ▸ le_top
  exact (Nat.not_succ_le_self n) (p.single hx (jets_iff_order.mpr hm))

theorem AtMost.first_nonzero (p : AtMost S f n) (hx : x ∈ roots S f) :
    ∃ j ∈ Icc 1 n, zeroOrder f x = (j : ℕ∞) ∧ Jets f x j ∧ iteratedDeriv j f x ≠ 0 := by
  let j := (zeroOrder f x).toNat
  have he : (j : ℕ∞) = zeroOrder f x := p.cast_order hx.1
  have hp := jets_iff_order.mpr he.le
  refine ⟨j,⟨ENat.natCast_le_natCast.mp ?_,p.single hx.1 hp⟩,he.symm,hp,?_⟩
  · rw [he,Nat.cast_one]; exact one_le_order.mpr hx.2
  · intro hj
    have h₁ : Jets f x (j+1) := by
      intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|h
      · exact hj
      exact hp _ h
    have hk := jets_iff_order.mp h₁
    rw [← he,ENat.natCast_le_natCast] at hk
    omega

theorem AtMost.sum_of_orders (p : AtMost S f n) : SumOfOrders S f n := by
  have hf := finite_of_encard_le_coe p.encard
  have hs (x) (h : x ∈ hf.toFinset) := hf.mem_toFinset.mp h
  let w := fun x => (zeroOrder f x).toNat
  have he (x) (hx : x ∈ hf.toFinset) : (w x : ℕ∞) = zeroOrder f x :=
    p.cast_order (hs x hx).1
  have h : ∑ x ∈ hf.toFinset, w x ≤ n := by
    apply p _ _ (fun x hx => (hs x hx).1)
    intro x hx
    refine ⟨ENat.natCast_le_natCast.mp ?_,jets_iff_order.mpr (he x hx).le⟩
    rw [he x hx,Nat.cast_one]
    exact one_le_order.mpr (hs x hx).2
  refine ⟨hf,?_⟩
  have hk := ENat.natCast_le_natCast.mpr h
  rw [Nat.cast_sum,Finset.sum_congr rfl he] at hk
  exact hk

theorem SumOfOrders.atMost (p : SumOfOrders S f n) : AtMost S f n := by
  intro s w hs hw
  have hi : s ⊆ p.finite.toFinset := by
    intro x hx
    refine p.finite.mem_toFinset.mpr ⟨hs x hx,?_⟩
    simpa using (hw x hx).2 0 (hw x hx).1
  apply ENat.natCast_le_natCast.mp
  rw [Nat.cast_sum]
  apply le_trans (Finset.sum_le_sum (fun x hx => jets_iff_order.mp (hw x hx).2))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hi (by intros; exact bot_le)).trans p.bound

theorem atMost_iff_sum_of_orders : AtMost S f n ↔ SumOfOrders S f n :=
  ⟨AtMost.sum_of_orders,SumOfOrders.atMost⟩

theorem SumOfOrders.exact (p : SumOfOrders S f n) (he : (roots S f).encard = (n : ℕ∞)) :
    ∑ x ∈ p.finite.toFinset, zeroOrder f x = (n : ℕ∞) := by
  apply le_antisymm p.bound
  have h : ∑ _x ∈ p.finite.toFinset, (1:ℕ∞) = n := by
    rw [← he,p.finite.encard_eq_coe_toFinset_card]
    simp
  rw [← h]
  exact Finset.sum_le_sum fun x hx => one_le_order.mpr (p.finite.mem_toFinset.mp hx).2

def CountsByOrder {b : Block} (w : Windows b) : Prop :=
  ∀ C : ℝ, ∃ r > 0, ∃ β > 0, ∀ θ : Params, ‖θ-Circuit.center‖ < r →
    ∀ B : ℝ → ℝ, Closing w.minus.big C β B →
      IsOpen (W w θ) ∧ OrdConnected (W w θ) ∧
      (∀ h ∈ W w θ, ContDiffAt ℝ 2 (logSlope b θ B) h ∧
        ContDiffAt ℝ 3 (delta b θ B) h ∧
        HasDerivAt (delta b θ B) (1-exp (logSlope b θ B h)) h) ∧
      SumOfOrders (W w θ) (logSlope b θ B) 2 ∧ SumOfOrders (W w θ) (delta b θ B) 3

theorem proposition_3_1_orders {b : Block} {w : Windows b} (hb : Small b)
    (hw : Admissible w) : CountsByOrder w := by
  intro C
  obtain ⟨β,hβ,hk⟩ := full_count hb hw C
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (hk.and hb.regular)
  refine ⟨r,hr,β,hβ,?_⟩
  intro θ ht B p
  obtain ⟨hk,g⟩ := h (by rwa [dist_eq_norm] : dist θ Circuit.center < r)
  obtain ⟨hs,hd⟩ := hk β le_rfl B p
  exact ⟨W_open w g.toGood,W_interval w g.toGood,
    fun _ hx => ⟨p.log_smooth g.toGood hx,p.delta_smooth g.toGood hx,p.delta_deriv g.toGood hx⟩,
    hs.sum_of_orders,hd.sum_of_orders⟩

theorem reference_orders : ∃ r > 0, ∀ b : Block, b.δ ≤ r →
    CountsByOrder (referenceWindows b) := by
  obtain ⟨r,hr,h⟩ := small_blocks
  exact ⟨r,hr,fun b hb => proposition_3_1_orders (h b hb) (reference_admissible b)⟩

theorem exists_orders : ∃ b : Block, CountsByOrder (referenceWindows b) := by
  obtain ⟨b,hb⟩ := exists_small
  exact ⟨b,proposition_3_1_orders hb (reference_admissible b)⟩

end I41.Count
