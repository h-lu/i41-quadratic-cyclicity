module

public import I41.Finite.Return

@[expose] public section

/-! Sharpness on one actual return interval. Saturation of either
multiplicity estimate forces all its zeros to be simple. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count
open Circuit I41.Finite

def roots (S : Set ℝ) (f : ℝ → ℝ) := {x ∈ S | f x = 0}

variable {S : Set ℝ} {f : ℝ → ℝ} {m : ℕ}

lemma AtMost.encard (p : AtMost S f m) : (roots S f).encard ≤ (m : ℕ∞) := by
  classical
  refine ENat.forall_natCast_le_iff_le.mp fun n hn => ?_
  obtain ⟨s,hs,he⟩ := exists_subset_encard_eq hn
  have hf := finite_of_encard_le_coe he.le
  have h₁ : ∀ x ∈ hf.toFinset, x ∈ roots S f := fun _ h => hs (hf.mem_toFinset.mp h)
  have h₂ := p hf.toFinset (fun _ => 1) (fun x hx => (h₁ x hx).1) (by
    intro x hx
    refine ⟨le_rfl,fun j hj => ?_⟩
    rw [Nat.lt_one_iff.mp hj,iteratedDeriv_zero]
    exact (h₁ x hx).2)
  rw [← he,hf.encard_eq_coe_toFinset_card,ENat.natCast_le_natCast]
  simpa using h₂

lemma AtMost.simple (p : AtMost S f m) (he : (roots S f).encard = (m : ℕ∞)) :
    ∀ x ∈ roots S f, deriv f x ≠ 0 := by
  classical
  intro x hx hd
  have hf := finite_of_encard_le_coe p.encard
  have hc : hf.toFinset.card = m :=
    ENat.natCast_inj.mp (hf.encard_eq_coe_toFinset_card.symm.trans he)
  have h₁ : ∀ t ∈ hf.toFinset, t ∈ roots S f := fun _ h => hf.mem_toFinset.mp h
  have h₂ := p hf.toFinset (fun t => 1 + if t = x then 1 else 0) (fun t ht => (h₁ t ht).1)
  have hu : ∑ t ∈ hf.toFinset, (1 + if t = x then 1 else 0) ≤ m := by
    apply h₂
    intro t ht
    refine ⟨Nat.le_add_right _ _,fun j hj => ?_⟩
    by_cases h : t = x
    · subst t
      rw [ite_eq_left rfl] at hj
      interval_cases j
      · simpa using hx.2
      · simpa using hd
    · rw [ite_eq_right h,add_zero] at hj
      rw [Nat.lt_one_iff.mp hj,iteratedDeriv_zero]
      exact (h₁ _ ht).2
  simp [Finset.sum_add_distrib,hc,hx] at hu

lemma AtMost.exhaust (p : AtMost S f m) {u : Fin m → ℝ}
    (hi : Injective u) (hu : ∀ i, u i ∈ roots S f) :
    roots S f = range u :=
  ((finite_range u).eq_of_subset_of_encard_le (range_subset_iff.mpr hu)
    (by simpa [hi.encard_range] using p.encard)).symm

variable {b : Block} {w : Windows b} {θ : Params} {B : ℝ → ℝ}

lemma between_roots (r : Return w θ B) {x y : ℝ} (h : x < y)
    (hx : x ∈ roots (W w θ) (delta b θ B)) (hy : y ∈ roots (W w θ) (delta b θ B)) :
    ∃ z ∈ Ioo x y, z ∈ roots (W w θ) (logSlope b θ B) := by
  have hi := (W_interval w r.good).out hx.1 hy.1
  obtain ⟨_,_,p⟩ := r.closing
  have hc : ContinuousOn (delta b θ B) (Icc x y) :=
    fun _ ht => (p.closing.delta_smooth r.good (hi ht)).continuousAt.continuousWithinAt
  obtain ⟨z,hz,hd⟩ := exists_deriv_eq_zero h hc (hx.2.trans hy.2.symm)
  have hW := hi (Ioo_subset_Icc_self hz)
  rw [(p.closing.delta_deriv r.good hW).deriv,sub_eq_zero] at hd
  exact ⟨z,hz,hW,(exp_eq_one_iff _).mp hd.symm⟩

structure Interlacing (b : Block) (w : Windows b) (θ : Params) (B : ℝ → ℝ) : Prop where
  displacement : (roots (W w θ) (delta b θ B)).encard = 3
  critical : (roots (W w θ) (logSlope b θ B)).encard = 2
  simple : ∀ x ∈ roots (W w θ) (delta b θ B), deriv (delta b θ B) x ≠ 0
  regular : ∀ z ∈ roots (W w θ) (logSlope b θ B), deriv (logSlope b θ B) z ≠ 0
  order : ∃ x : Fin 3 → ℝ, StrictMono x ∧ range x = roots (W w θ) (delta b θ B) ∧
    ∃ y ∈ Ioo (x 0) (x 1), ∃ z ∈ Ioo (x 1) (x 2), roots (W w θ) (logSlope b θ B) = {y,z}

theorem interlacing (r : Return w θ B)
    (he : (roots (W w θ) (delta b θ B)).encard = 3) :
    Interlacing b w θ B := by
  have hf := finite_of_encard_le_coe r.count.encard
  have hc : hf.toFinset.card = 3 :=
    ENat.natCast_inj.mp (hf.encard_eq_coe_toFinset_card.symm.trans (by simpa using he))
  let x := hf.toFinset.orderEmbOfFin hc
  have hi (i : Fin 3) : x i ∈ roots (W w θ) (delta b θ B) :=
    hf.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ hc i)
  obtain ⟨y,hy,h₁⟩ := between_roots r (x.strictMono (by decide : (0:Fin 3) < 1)) (hi 0) (hi 1)
  obtain ⟨z,hz,h₂⟩ := between_roots r (x.strictMono (by decide : (1:Fin 3) < 2)) (hi 1) (hi 2)
  have hne := (hy.2.trans hz.1).ne
  have hs : {y,z} ⊆ roots (W w θ) (logSlope b θ B) :=
    insert_subset h₁ (singleton_subset_iff.mpr h₂)
  have hpair := ((finite_singleton z).insert y).eq_of_subset_of_encard_le hs
    (by rw [encard_pair hne];simpa using r.slopes.encard)
  have hd : (roots (W w θ) (logSlope b θ B)).encard = 2 := by
    rw [← hpair,encard_pair hne]
  refine ⟨he,hd,r.count.simple (by simpa using he),r.slopes.simple (by simpa using hd),
    x,x.strictMono,?_,y,hy,z,hz,hpair.symm⟩
  rw [show x = hf.toFinset.orderEmbOfFin hc from rfl,Finset.range_orderEmbOfFin,hf.coe_toFinset]

end I41.Count
