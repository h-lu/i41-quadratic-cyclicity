module

public import I41.Lower.Slopes

@[expose] public section

/-!
Three fixed disjoint rational windows and a common derivative margin.
The certificate is uniform in h for all sufficiently small positive h.
-/
noncomputable section
open Set Filter Topology
namespace I41.Lower

def left : Fin 3 → ℝ := ![1/10,489/500,1997/2000]
def right : Fin 3 → ℝ := ![1/8,49/50,999/1000]

theorem window_range (i : Fin 3) : 0 < left i ∧ left i < right i ∧ right i < 1 := by
  fin_cases i <;> norm_num [left,right]

theorem window_order {i j : Fin 3} (h : i < j) : right i < left j := by
  fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num [left,right]

theorem window_subset (i : Fin 3) : Icc (left i) (right i) ⊆ Ioo (0:ℝ) 1 :=
  fun _ h => ⟨(window_range i).1.trans_le h.1, h.2.trans_lt (window_range i).2.2⟩

def Brackets (g : ℝ → ℝ) : Prop :=
  ∀ i : Fin 3, g (left i) * g (right i) < 0

def Separated (g : ℝ → ℝ) : Prop :=
  ∀ i : Fin 3, ∀ t ∈ Icc (left i) (right i), 1/100 ≤ |deriv g t|

theorem model_brackets : ∀ᶠ h in 𝓝[>] (0:ℝ), Brackets (scaled h) := by
  have h₁ := probe_pos (r := 1/10) (d := 51/50) (by norm_num [mem_Ioo])
    (by norm_num) (by norm_num) (by norm_num)
  have h₂ := probe_neg (r := 1/8) (d := 24/25) (by norm_num [mem_Ioo])
    (by norm_num) (by norm_num) (by norm_num)
  have h₃ := probe_neg (r := 489/500) (d := 213/4000) (by norm_num [mem_Ioo])
    (by norm_num) (by norm_num) (by norm_num)
  have h₄ := probe_pos (r := 49/50) (d := 1/20) (by norm_num [mem_Ioo])
    (by norm_num) (by norm_num) (by norm_num)
  have h₅ := probe_pos (r := 1997/2000) (d := 133/10000) (by norm_num [mem_Ioo])
    (by norm_num) (by norm_num) (by norm_num)
  have h₆ := probe_neg (r := 999/1000) (d := 23/2000) (by norm_num [mem_Ioo])
    (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [self_mem_nhdsWithin,h₁,h₂,h₃,h₄,h₅,h₆] with h hh ha hb hc hd he hf i
  have hp := pow_pos (show 0 < h from hh) 5
  fin_cases i
  · exact mul_neg_of_pos_of_neg (div_pos ha hp) (div_neg_of_neg_of_pos hb hp)
  · exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hc hp) (div_pos hd hp)
  · exact mul_neg_of_pos_of_neg (div_pos he hp) (div_neg_of_neg_of_pos hf hp)

theorem model_separated : ∀ᶠ h in 𝓝[>] (0:ℝ), Separated (scaled h) := by
  have h₁ := descending_window (a := 1/10) (b := 1/8) (d := 4/5) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := ascending_window (a := 489/500) (b := 49/50) (d := 3/50) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₃ := descending_window (a := 1997/2000) (b := 999/1000) (d := 1/100) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [h₁,h₂,h₃] with h ha hb hc i t ht
  fin_cases i
  · exact (neg_le_neg (ha t ht)).trans' (by simp) |>.trans (neg_le_abs _)
  · exact (hb t ht).trans (le_abs_self _)
  · exact (neg_le_neg (hc t ht)).trans' (by simp) |>.trans (neg_le_abs _)

lemma bracket_root {a b : ℝ} {g : ℝ → ℝ} (hab : a < b) (hc : ContinuousOn g (Icc a b))
    (h : g a * g b < 0) : ∃ t ∈ Ioo a b, g t = 0 := by
  have hex : 0 ∈ g '' Icc a b := by
    rcases mul_neg_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact intermediate_value_Icc' hab.le hc ⟨h₂.le,h₁.le⟩
    · exact intermediate_value_Icc hab.le hc ⟨h₁.le,h₂.le⟩
  obtain ⟨t,ht,he⟩ := hex
  refine ⟨t,⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩,he⟩
  · rintro rfl; simp [he] at h
  · rintro rfl; simp [he] at h

lemma pick_roots {g : ℝ → ℝ} (hg : Brackets g)
    (hc : ∀ i, ContinuousOn g (Icc (left i) (right i))) :
    ∃ t : Fin 3 → ℝ, StrictMono t ∧ ∀ i, t i ∈ Ioo (left i) (right i) ∧ g (t i) = 0 := by
  choose t ht he using fun i => bracket_root (window_range i).2.1 (hc i) (hg i)
  exact ⟨t,fun i j hij => (ht i).2.trans ((window_order hij).trans (ht j).1),
    fun i => ⟨ht i,he i⟩⟩

theorem three_simple_model :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Brackets (scaled h) ∧ Separated (scaled h) ∧
      ∃ t : Fin 3 → ℝ, StrictMono t ∧ ∀ i, t i ∈ Ioo (left i) (right i) ∧
        scaled h (t i) = 0 ∧ deriv (scaled h) (t i) ≠ 0 := by
  filter_upwards [self_mem_nhdsWithin,model_brackets,model_separated] with h hh hb hs
  obtain ⟨t,ht,he⟩ := pick_roots hb (fun i => (scaled_cont hh).mono (window_subset i))
  refine ⟨hb,hs,t,ht,fun i => ⟨(he i).1,(he i).2,?_⟩⟩
  exact abs_pos.mp ((by norm_num : (0:ℝ) < 1/100).trans_le (hs i _ (Ioo_subset_Icc_self (he i).1)))

end I41.Lower
