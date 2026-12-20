module

public import I41.Count.Orders
public import I41.Result

@[expose] public section

/-! The sum in the actual original coordinates agrees with a sum
over the first nonzero derivatives on the common section. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41
open Circuit I41.Finite I41.Reduction I41.Count

variable {F : QuadField} {A : Aff} {c δ ε : ℝ} {θ : Params}
  {b : Block} {w : Windows b} {B : ℝ → ℝ} {Γ : Orbit} {h : ℝ}

theorem Capture.order_eq_zeroOrder (b : Block) (θ : Params) (B : ℝ → ℝ) (h : ℝ) :
    Capture.order b θ B h = zeroOrder (I41.Count.delta b θ B) h := by
  have he : (fun t => Capture.shift (back b θ B) h t-t) =
      fun t => -I41.Count.delta b θ B (h+t) := by
    funext t; simp only [Capture.shift,back,comp_apply,I41.Count.delta];ring
  unfold Capture.order returnMultiplicity zeroOrder
  congr 1
  ext x
  simp only [he,iteratedDeriv_fun_neg,iteratedDeriv_comp_const_add,add_zero,neg_ne_zero]

theorem Reduction.OnSection.order_eq (p : OnSection w F A θ B Γ h) :
    limitCycleMultiplicity F Γ = zeroOrder (I41.Count.delta b θ B) h :=
  p.multiplicity.trans (Capture.order_eq_zeroOrder _ _ _ _)

theorem Reduction.OnSection.first_nonzero (p : OnSection w F A θ B Γ h) (r : Return w θ B) :
    ∃ j ∈ Icc (1:ℕ) 3, limitCycleMultiplicity F Γ = (j : ℕ∞) ∧
      (∀ i < j, iteratedDeriv i (I41.Count.delta b θ B) h = 0) ∧
      iteratedDeriv j (I41.Count.delta b θ B) h ≠ 0 := by
  rw [p.order_eq]
  exact r.count.first_nonzero ⟨p.domain,p.zero⟩

lemma Reduction.Shared.finite (s : Shared w F δ A c θ B) : (periodicNear F δ).Finite := by
  rw [← s.counted_eq]
  exact finite_of_encard_le_coe (k:=3) (by simpa [n] using (n_le_multiplicityCount F δ).trans s.bound)

theorem Reduction.Shared.order_sum (s : Shared w F δ A c θ B) :
    multiplicityCount F δ =
      ∑ Γ ∈ s.finite.toFinset, zeroOrder (I41.Count.delta b θ B) (input w A Γ) := by
  have eq : ∑ Γ ∈ s.finite.toFinset, limitCycleMultiplicity F Γ =
      ∑ Γ ∈ s.finite.toFinset, zeroOrder (I41.Count.delta b θ B) (input w A Γ) :=
    Finset.sum_congr rfl (fun _ hx => (s.on_section (s.finite.mem_toFinset.mp hx)).order_eq)
  rw [← eq]
  apply le_antisymm
  · refine iSup_le fun S => iSup_le fun hS => Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro Γ hΓ
      exact s.finite.mem_toFinset.mpr ⟨(hS Γ hΓ).1.1,(hS Γ hΓ).2⟩
    · intros;exact bot_le
  · refine le_iSup_of_le _ (le_iSup_of_le ?_ le_rfl)
    intro Γ hΓ
    change Γ ∈ counted F δ
    rw [s.counted_eq]
    exact s.finite.mem_toFinset.mp hΓ

theorem Realization.order_totals {images : Fin 3 → Orbit} {u : Fin 3 → ℝ}
    (p : Realization w F δ A c θ B images u) :
    (∑ x ∈ p.actual.slopes.sum_of_orders.finite.toFinset,
      zeroOrder (I41.Count.logSlope b θ B) x) = 2 ∧
    (∑ x ∈ p.actual.count.sum_of_orders.finite.toFinset,
      zeroOrder (I41.Count.delta b θ B) x) = 3 :=
  ⟨p.actual.slopes.sum_of_orders.exact p.tight.critical,
    p.actual.count.sum_of_orders.exact p.tight.displacement⟩

/-- Uniformly in all twelve real coefficients, the geometric count is
the cardinality of a finite set of actual periodic images. Its weighted
analogue is the sum of orders on the same section, one term per image. -/
theorem actual_order_sum :
    ∃ (b : Block) (w : Windows b) (G : Transfer), ∃ δ > 0, ∀ᶠ F in 𝓝 base,
      ∃ (A : Aff) (c : ℝ) (θ : Params), Shared w F δ A c θ (G θ) ∧
      ∀ ε ∈ Ioc 0 δ, ∃ hf : (periodicNear F ε).Finite,
        counted F ε = periodicNear F ε ∧ InjOn (input w A) (periodicNear F ε) ∧
        (∀ Γ ∈ periodicNear F ε,
          OnSection w F A θ (G θ) Γ (input w A Γ) ∧
          ∃ j ∈ Icc (1:ℕ) 3, limitCycleMultiplicity F Γ = (j : ℕ∞) ∧
            (∀ i < j, iteratedDeriv i (I41.Count.delta b θ (G θ)) (input w A Γ) = 0) ∧
            iteratedDeriv j (I41.Count.delta b θ (G θ)) (input w A Γ) ≠ 0) ∧
        n F ε = (hf.toFinset.card : ℕ∞) ∧
        multiplicityCount F ε =
          ∑ Γ ∈ hf.toFinset, zeroOrder (I41.Count.delta b θ (G θ)) (input w A Γ) ∧
        multiplicityCount F ε ≤ 3 := by
  obtain ⟨b,w,G,δ,hδ,H⟩ := exists_shared
  refine ⟨b,w,G,δ,hδ,?_⟩
  filter_upwards [H] with F hF
  obtain ⟨A,c,θ,s⟩ := hF
  refine ⟨A,c,θ,s,fun ε hε => ?_⟩
  have r := s.shrink hε.2
  refine ⟨r.finite,r.counted_eq,r.injective,fun Γ hΓ =>
    ⟨r.on_section hΓ,(r.on_section hΓ).first_nonzero (r.actual ⟨Γ,hΓ⟩)⟩,?_,r.order_sum,r.bound⟩
  rw [n,r.counted_eq,r.finite.encard_eq_coe_toFinset_card]

end I41
