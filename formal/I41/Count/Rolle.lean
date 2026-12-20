module

public import I41.Problem

@[expose] public section

/-! The multiplicity convention of v4 Proposition 3.1. A zero with
vanishing derivatives of orders 0 through j contributes at least j+1.
The one-step sorted-list argument is adapted from the author's repeated
Rolle proof in I41.Common.Poincare, now on any order-connected domain. -/

noncomputable section
open Set Filter Topology Real Function
namespace I41.Count

def Jets (f : ℝ → ℝ) (x : ℝ) (m : ℕ) : Prop :=
  ∀ j < m, iteratedDeriv j f x = 0

def AtMost (W : Set ℝ) (f : ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ (S : Finset ℝ) (w : ℝ → ℕ), (∀ x ∈ S, x ∈ W) →
    (∀ x ∈ S, 1 ≤ w x ∧ Jets f x (w x)) → (∑ x ∈ S, w x) ≤ n

variable {W : Set ℝ} {f g : ℝ → ℝ} {n : ℕ} {x : ℝ}

lemma AtMost.single (h : AtMost W f n) (hx : x ∈ W) {m : ℕ} (hm : Jets f x m) : m ≤ n := by
  by_cases h0 : m = 0
  · simp [h0]
  simpa using h {x} (fun _ => m) (by simpa) (by simpa using And.intro (Nat.one_le_iff_ne_zero.mpr h0) hm)

private lemma getElem_le_of_pairwise {L : List ℝ} (hL : L.Pairwise (· ≤ ·))
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hij : i ≤ j) :
    L[i] ≤ L[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.1 hL) i j hi hj hlt

theorem step (hW : OrdConnected W) (hf : ContinuousOn f W)
    {S : Finset ℝ} {w : ℝ → ℕ} (hS_ne : S.Nonempty)
    (hmem : ∀ x ∈ S, x ∈ W) (hw : ∀ x ∈ S, 1 ≤ w x ∧ Jets f x (w x)) :
    ∃ (U : Finset ℝ) (v : ℝ → ℕ), (∀ x ∈ U, x ∈ W) ∧
      (∀ x ∈ U, 1 ≤ v x ∧ Jets (deriv f) x (v x)) ∧
      (∑ x ∈ S, w x) ≤ (∑ x ∈ U, v x) + 1 := by
  classical
  let L : List ℝ := S.sort (· ≤ ·)
  have hL_len : L.length = S.card := S.length_sort _
  have hL_sorted : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hL_nodup : L.Nodup := S.sort_nodup _
  have hL_strict : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j → L[i] < L[j] := by
    intro i j hi hj hij
    exact (List.pairwise_iff_getElem.1 hL_sorted) i j hi hj hij |>.lt_of_ne
      (fun heq => Nat.ne_of_lt hij (hL_nodup.getElem_inj_iff.1 heq))
  have hL_mem_S : ∀ (i : ℕ) (hi : i < L.length), L[i] ∈ S := fun i hi =>
    (S.mem_sort (· ≤ ·)).1 (List.getElem_mem hi)
  have hRolle : ∀ i : Fin (L.length - 1),
      ∃ y ∈ Set.Ioo L[i.1] L[i.1 + 1], deriv f y = 0 := by
    intro i
    have hi1 : i.1 < L.length := lt_of_lt_of_le i.2 (Nat.sub_le _ _)
    have hi2 : i.1 + 1 < L.length := by omega
    have hlt : L[i.1] < L[i.1 + 1] := hL_strict i.1 (i.1 + 1) hi1 hi2 (Nat.lt_succ_self _)
    have hsub : Set.Icc L[i.1] L[i.1 + 1] ⊆ W :=
      hW.out (hmem _ (hL_mem_S i.1 hi1)) (hmem _ (hL_mem_S (i.1 + 1) hi2))
    have hcont : ContinuousOn f (Set.Icc L[i.1] L[i.1 + 1]) := hf.mono hsub
    have hfa : f L[i.1] = 0 := by
      simpa [iteratedDeriv_zero] using (hw _ (hL_mem_S i.1 hi1)).2 0 (hw _ (hL_mem_S i.1 hi1)).1
    have hfb : f L[i.1 + 1] = 0 := by
      simpa [iteratedDeriv_zero] using (hw _ (hL_mem_S (i.1 + 1) hi2)).2 0 (hw _ (hL_mem_S (i.1 + 1) hi2)).1
    exact exists_deriv_eq_zero hlt hcont (by rw [hfa, hfb])
  choose y hy_Ioo hy_deriv using hRolle
  have hy_notin_S : ∀ i : Fin (L.length - 1), y i ∉ S := by
    intro i hyS
    obtain ⟨j, hj_len, hj_eq⟩ := List.getElem_of_mem ((S.mem_sort (· ≤ ·)).2 hyS)
    have hi1 : i.1 < L.length := lt_of_lt_of_le i.2 (Nat.sub_le _ _)
    have hi2 : i.1 + 1 < L.length := by omega
    rcases le_or_gt j i.1 with hle | hgt
    · have hle' : L[j] ≤ L[i.1] := getElem_le_of_pairwise hL_sorted hj_len hi1 hle
      rw [hj_eq] at hle'
      exact absurd (hy_Ioo i).1 (not_lt.2 hle')
    · have hge' : i.1 + 1 ≤ j := hgt
      have hle' : L[i.1 + 1] ≤ L[j] := getElem_le_of_pairwise hL_sorted hi2 hj_len hge'
      rw [hj_eq] at hle'
      exact absurd (hy_Ioo i).2 (not_lt.2 hle')
  have hy_inj : Function.Injective y := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h1 : i.1 + 1 ≤ j.1 := hlt
      have hi2 : i.1 + 1 < L.length := by omega
      have hj1 : j.1 < L.length := by omega
      have hle : L[i.1 + 1] ≤ L[j.1] := getElem_le_of_pairwise hL_sorted hi2 hj1 h1
      have : y i < y j := (hy_Ioo i).2.trans (hle.trans_lt (hy_Ioo j).1)
      exact this.ne hij
    · have h1 : j.1 + 1 ≤ i.1 := hgt
      have hj2 : j.1 + 1 < L.length := by omega
      have hi1 : i.1 < L.length := by omega
      have hle : L[j.1 + 1] ≤ L[i.1] := getElem_le_of_pairwise hL_sorted hj2 hi1 h1
      have : y j < y i := (hy_Ioo j).2.trans (hle.trans_lt (hy_Ioo i).1)
      exact this.ne hij.symm
  let S₁ : Finset ℝ := S.filter (fun x => 2 ≤ w x)
  let S₂ : Finset ℝ := Finset.univ.image y
  let S' : Finset ℝ := S₁ ∪ S₂
  let w' : ℝ → ℕ := fun z => if z ∈ S then w z - 1 else 1
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    rintro z hz₁ hz₂
    rw [Finset.mem_image] at hz₂
    obtain ⟨i, _, rfl⟩ := hz₂
    exact hy_notin_S i (Finset.mem_filter.1 hz₁).1
  have hmem' : ∀ z ∈ S', z ∈ W := by
    intro z hz
    rcases Finset.mem_union.1 hz with hz₁ | hz₂
    · exact hmem z (Finset.mem_filter.1 hz₁).1
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hz₂
      have hi1 : i.1 < L.length := lt_of_lt_of_le i.2 (Nat.sub_le _ _)
      have hi2 : i.1 + 1 < L.length := by omega
      exact hW.out (hmem _ (hL_mem_S i.1 hi1)) (hmem _ (hL_mem_S (i.1 + 1) hi2))
        (Set.Ioo_subset_Icc_self (hy_Ioo i))
  have hw' : ∀ z ∈ S', 1 ≤ w' z ∧ ∀ j < w' z, iteratedDeriv j (deriv f) z = 0 := by
    intro z hz
    rcases Finset.mem_union.1 hz with hz₁ | hz₂
    · have hzS := (Finset.mem_filter.1 hz₁).1
      have hw2 := (Finset.mem_filter.1 hz₁).2
      refine ⟨by dsimp [w']; rw [ite_eq_left hzS]; omega, fun j hj => ?_⟩
      dsimp [w'] at hj; rw [ite_eq_left hzS] at hj
      rw [← iteratedDeriv_succ']
      exact (hw z hzS).2 (j + 1) (by omega)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hz₂
      refine ⟨by dsimp [w']; rw [ite_eq_right (hy_notin_S i)], fun j hj => ?_⟩
      dsimp [w'] at hj; rw [ite_eq_right (hy_notin_S i)] at hj
      rw [Nat.lt_one_iff.1 hj, iteratedDeriv_zero]
      exact hy_deriv i
  have hsum' : (∑ x ∈ S, w x) ≤ (∑ z ∈ S', w' z) + 1 := by
    rw [Finset.sum_union hdisj]
    have hS₁_sum : ∑ z ∈ S₁, w' z = ∑ x ∈ S, (w x - 1) := by
      have heq1 : ∑ z ∈ S₁, w' z = ∑ z ∈ S₁, (w z - 1) :=
        Finset.sum_congr rfl fun z hz => by dsimp [w']; rw [ite_eq_left (Finset.mem_filter.1 hz).1]
      rw [heq1]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hxS hx_not => ?_
      have h1 : 1 ≤ w x := (hw x hxS).1
      have hlt2 : ¬ 2 ≤ w x := fun h2 => hx_not (Finset.mem_filter.2 ⟨hxS, h2⟩)
      omega
    have hS₂_sum : ∑ z ∈ S₂, w' z = S.card - 1 := by
      have heq2 : ∑ z ∈ S₂, w' z = ∑ _ ∈ S₂, (1 : ℕ) :=
        Finset.sum_congr rfl fun z hz => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hz
          dsimp [w']; rw [ite_eq_right (hy_notin_S i)]
      rw [heq2, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_image_of_injective _ hy_inj, Finset.card_fin, hL_len]
    have h_sub_sum : (∑ x ∈ S, w x) = (∑ x ∈ S, (w x - 1)) + S.card := by
      calc ∑ x ∈ S, w x = ∑ x ∈ S, ((w x - 1) + 1) :=
            Finset.sum_congr rfl fun x hx => (Nat.sub_add_cancel (hw x hx).1).symm
        _ = ∑ x ∈ S, (w x - 1) + ∑ _ ∈ S, 1 := Finset.sum_add_distrib
        _ = ∑ x ∈ S, (w x - 1) + S.card := by simp
    have hcard_pos : 1 ≤ S.card := Finset.card_pos.2 hS_ne
    omega
  exact ⟨S',w',hmem',hw',hsum'⟩

theorem AtMost.rolle (hd : AtMost W (deriv f) n) (hW : OrdConnected W) (hf : ContinuousOn f W) :
    AtMost W f (n+1) := by
  intro S w hmem hw
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨U,v,hU,hv,hs⟩ := step hW hf hne hmem hw
  exact hs.trans (Nat.add_le_add_right (hd U v hU hv) 1)

/-- It suffices to transfer orders up to n+1, even for smooth flat zeros. -/
theorem AtMost.transfer (h : AtMost W f n)
    (ht : ∀ x ∈ W, ∀ m ≤ n+1, Jets g x m → Jets f x m) : AtMost W g n := by
  intro S w hmem hw
  refine h S w hmem fun x hx => ⟨(hw x hx).1,?_⟩
  have hx' := hmem x hx
  by_cases he : w x ≤ n+1
  · exact ht x hx' _ he (hw x hx).2
  have hz : Jets g x (n+1) := fun j hj => (hw x hx).2 j (hj.trans (not_le.mp he))
  exact False.elim ((Nat.not_succ_le_self n) (h.single hx' (ht x hx' _ le_rfl hz)))

end I41.Count
