module

public import I41.Capture.Seed

@[expose] public section

/-! The smaller height and minimum-speed bounds used in v4 Lemma 2.4.
The count itself stays on the full open interval W. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41.Capture
open Circuit I41.Finite

variable {b : Block} {w : Windows b} {θ : Params} {Γ : Orbit} {h v d c : ℝ} {B : ℝ → ℝ}

lemma through_on_orbit (g : Good b θ) (p : IsPeriodicOrbit (field θ) Γ)
    (hh : Through b θ h) (hp : affine b.δ h ∈ Γ) (hv : v ∈ b.span) :
    affine v (Circuit.height b θ v h) ∈ Γ ∧ Circuit.height b θ v h ∈ Ioc 0 (2*b.top) := by
  obtain ⟨γ,_,h₀,hγ⟩ := exists_isMinimalPeriodParam p _ hp
  obtain ⟨L,hL,u,hu,_,he,_,hd,_⟩ := hh.physical g
  have hs : segment b (path b θ h) (b.index v) ∈ u '' Icc 0 L := by
    rw [he]
    exact mem_image_of_mem _ (b.index_mem hv)
  rw [Circuit.segment,Block.x_index] at hs
  obtain ⟨t,ht,ht'⟩ := hs
  have hm := quadField_ode_unique isPreconnected_Icc (left_mem_Icc.mpr hL.le)
    (fun t _ => (hγ.2.1 t).hasDerivWithinAt) hd (h₀.trans hu.symm) t ht
  rw [hγ.2.2.2.1]
  exact ⟨⟨t,hm.trans ht'⟩,(hh.graph g).positive _ (b.index_mem hv),
    (bounded_graph g (hh.graph g) hh.1.2 _ (b.index_mem hv)).le⟩

lemma small_section (b : Block) (hd : 0 < d) (hc : 0 < c) :
    ∃ η > 0, ∀ᶠ θ in 𝓝 Circuit.center, ∀ Γ, IsPeriodicOrbit (field θ) Γ → Near η Γ →
      ∀ h, Through b θ h → affine b.δ h ∈ Γ → sigma b θ h < d ∧ H b θ h ∈ Ioo 0 c := by
  have hi : ∀ᶠ k : Params × ℝ in 𝓝 (Circuit.center,0),
      D k.1 (gamma k.1) k.2 < d ∧ k.2 < c := by
    have hm : Continuous (fun k : Params × ℝ => D k.1 (gamma k.1) k.2) := by
      unfold D M ell gamma;fun_prop
    have h₀ : D Circuit.center (gamma Circuit.center) 0 < d := by
      simpa [D,M,gamma,Circuit.center] using hd
    exact ((hm.tendsto (Circuit.center,0)).eventually_lt_const h₀).and
      ((continuousAt_snd (p:=(Circuit.center,(0:ℝ)))).tendsto.eventually_lt_const hc)
  rw [nhds_prod_eq] at hi
  obtain ⟨a,ha,k,hk,hak⟩ := eventually_prod_iff.mp hi
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp hk
  have hz : ∀ᶠ θ in 𝓝 Circuit.center, zΓ (gamma θ) < ε/2 := by
    have hv : Continuous (fun θ => zΓ (gamma θ)) := by unfold zΓ gamma;fun_prop
    exact (hv.tendsto Circuit.center).eventually_lt_const (show zΓ (gamma Circuit.center) < ε/2 by
      simpa [gamma,Circuit.center,zΓ] using half_pos hε)
  obtain ⟨η,hη,h₁⟩ := close_chart b (half_pos hε)
  refine ⟨η,hη,?_⟩
  filter_upwards [ha,hz,good_near b,gamma_near b] with θ hθ hzθ g hγ Γ p q h hh hp
  obtain ⟨hm,hH⟩ := through_on_orbit g p hh hp hγ
  let y := H b θ h
  have hpos : 0 < y := hH.1
  have hy : 0 < (affine (gamma θ) y).2 := one_div_pos.mpr hpos
  obtain ⟨hv,hw⟩ := chart_affine (v:=gamma θ) hpos
  have hV : |V (affine (gamma θ) y)| ≤ 2*b.δ := by
    rw [hv];exact (abs_le.mpr hγ).trans (by linarith [b.δpos])
  have h₀ := h₁ Γ q (affine (gamma θ) y) hm hy hV (by rw [hw];exact hH.2)
  rw [hv,hw] at h₀
  have hky : k y := he (by rw [Real.dist_eq,sub_zero,abs_of_pos hpos];linarith only [hzθ,(abs_lt.mp h₀).2])
  obtain ⟨hq,hu⟩ := hak hθ hky
  have hu' := (hh.min_speed g).2 _ (b.index_mem hγ)
  rw [Block.x_index] at hu'
  exact ⟨hu'.trans_lt hq,hpos,hu⟩

theorem capture (w : Windows b) {d' : ℝ} (hd : 0 < d) (hdd : d < d') (hc : 0 < c) :
    ∃ η > 0, ∀ᶠ θ in 𝓝 Circuit.center, ∀ Γ, IsPeriodicOrbit (field θ) Γ → Near η Γ →
      ∀ B, Ready w θ B →
        (neck θ).Passing ∧ ∃! h, h ∈ Hits w Γ ∧ exitHeight b θ h ∈ w.minus.core ∧
          h ∈ clipped w θ d' c ∧ sigma b θ h < d ∧ I41.Count.delta b θ B h = 0 ∧
          Γ ∩ ray b = {affine b.δ h} := by
  obtain ⟨a,ha,h₁⟩ := near_located w
  obtain ⟨e,he,h₂⟩ := small_section b hd hc
  refine ⟨min a e,lt_min ha he,?_⟩
  filter_upwards [h₁,h₂] with θ hl hs Γ p q B r
  have H := hl Γ p (q.mono (min_le_left _ _))
  obtain ⟨z,hz⟩ := H.seed
  obtain ⟨hW,hT,_⟩ := H.passage r hz
  obtain ⟨hσ,hh⟩ := hs Γ p (q.mono (min_le_right _ _)) z hW.1 hz.2
  have heq := (H.prime r hz).1
  refine ⟨H.passing r,z,⟨hz,hT,⟨hW,hσ.trans hdd,hh⟩,hσ,sub_eq_zero.mpr (H.fixed r hz).symm,heq⟩,?_⟩
  rintro y ⟨hy,_,_,_,_,hey⟩
  have he := singleton_eq_singleton_iff.mp (hey.symm.trans heq)
  exact (chart_affine (v:=b.δ) (face_range hy.1).1).2.symm.trans
    ((congrArg Z he).trans (chart_affine (face_range hz.1).1).2)

/-- Full capture with all windows fixed before d, d' and c are chosen. -/
theorem lemma_2_4 :
    ∃ (b : Block) (w : Windows b) (F : Transfer),
      ∀ d d' c : ℝ, 0 < d → d < d' → 0 < c →
        ∃ η > 0, ∀ᶠ θ in 𝓝 Circuit.center, ∀ Γ, IsPeriodicOrbit (field θ) Γ → Near η Γ →
          (neck θ).Passing ∧ Return w θ (F θ) ∧
            ∃! h, h ∈ Hits w Γ ∧ exitHeight b θ h ∈ w.minus.core ∧
              h ∈ clipped w θ d' c ∧ sigma b θ h < d ∧ I41.Count.delta b θ (F θ) h = 0 ∧
              Γ ∩ ray b = {affine b.δ h} := by
  obtain ⟨b,w,F,hr⟩ := exists_ready
  refine ⟨b,w,F,fun _ _ _ hd hdd hc => ?_⟩
  obtain ⟨η,hη,h⟩ := capture w hd hdd hc
  refine ⟨η,hη,?_⟩
  filter_upwards [hr,h] with θ r ha Γ p q
  obtain ⟨hp,hh⟩ := ha Γ p q _ r
  exact ⟨hp,r.passing hp,hh⟩

end I41.Capture
