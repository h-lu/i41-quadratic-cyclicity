module

public import I41.Sharp

@[expose] public section

/-! Retain the individual endpoint and Floquet signs, giving two
attracting cycles and one repelling cycle for the very same field. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Lower

def direction (i : Fin 3) (x : ℝ) : Prop := if i = 1 then 0 < x else x < 0

def Signed (g : ℝ → ℝ) : Prop :=
  ∀ i : Fin 3, direction i (-g (left i)) ∧ direction i (g (right i))

def Directed (h : ℝ) : Prop :=
  ∀ i : Fin 3, ∀ r ∈ Icc (left i) (right i), direction i (deriv (scaled h) r)

lemma model_direction : ∀ᶠ h in 𝓝[>] (0:ℝ), Directed h := by
  have h₁ := descending_window (a:=1/10) (b:=1/8) (d:=4/5) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := ascending_window (a:=489/500) (b:=49/50) (d:=3/50) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₃ := descending_window (a:=1997/2000) (b:=999/1000) (d:=1/100) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [h₁,h₂,h₃] with h ha hb hc i r hr
  fin_cases i
  · exact lt_of_le_of_lt (ha _ hr) (by norm_num)
  · exact lt_of_lt_of_le (by norm_num) (hb _ hr)
  · exact lt_of_le_of_lt (hc _ hr) (by norm_num)

variable {h k ρ r : ℝ}

lemma signed_endpoints (H : Chosen h k) (hd : Directed h) :
    Signed (model h) := by
  intro i
  have hab := (window_range i).2.1
  have hc := (scaled_cont H.hh).mono (window_subset i)
  have hp := H.brackets i
  have hu := pow_pos H.hh 5
  have hn (x : ℝ) (hx : scaled h x < 0) : model h x < 0 := by
    simpa using (div_lt_iff₀ hu).mp hx
  unfold direction
  split_ifs with hi
  · have ht : StrictMonoOn (scaled h) (Icc (left i) (right i)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
      intro x hx
      simpa [direction,hi] using hd i x (interior_subset hx)
    have hx := ht (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
    rcases mul_neg_iff.mp hp with ⟨a,b⟩|⟨a,b⟩
    · exact (hx.not_ge (b.trans a).le).elim
    · exact ⟨neg_pos.mpr (hn _ a),(div_pos_iff_of_pos_right hu).mp b⟩
  · have ht : StrictAntiOn (scaled h) (Icc (left i) (right i)) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
      intro x hx
      simpa [direction,hi] using hd i x (interior_subset hx)
    have hx := ht (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
    rcases mul_neg_iff.mp hp with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨neg_lt_zero.mpr ((div_pos_iff_of_pos_right hu).mp a),hn _ b⟩
    · exact (hx.not_ge (a.trans b).le).elim

lemma direction.tendsto {α : Type*} {l : Filter α} {i : Fin 3} {x : ℝ} {f : α → ℝ}
    (p : direction i x) (h : Tendsto f l (𝓝 x)) : ∀ᶠ a in l, direction i (f a) := by
  unfold direction at *
  split_ifs at * with hi
  · exact h.eventually_const_lt p
  · exact h.eventually_lt_const p

theorem Chosen.signed_shots (H : Chosen h k) (hd : Directed h) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), Signed ((tuned h).shoot k ρ) := by
  refine eventually_all.mpr fun i => ?_
  have hl := H.ready _ (window_band i (left_mem_Icc.mpr (window_range i).2.1.le))
  have hr := H.ready _ (window_band i (right_mem_Icc.mpr (window_range i).2.1.le))
  have h₁ := hl.shoot_limit tendsto_id tendsto_const_nhds
  have h₂ := hr.shoot_limit tendsto_id tendsto_const_nhds
  rw [target_eq H.hm] at h₁ h₂
  have hi := signed_endpoints H hd i
  exact (hi.1.tendsto h₁.neg).and (hi.2.tendsto h₂)

lemma Chosen.sign_relation (H : Chosen h k) (hp : (tuned h).Ready k r) :
    ∃ a > 0, deriv (scaled h) r = (exp ((tuned h).logTarget r)-1)*a := by
  let x := (tuned h).P (-r)
  let y := (tuned h).P ((tuned h).partner r)
  have hx : 0 < x := hp.minus.hk.trans hp.minus.at_b.2
  have hy : 0 < y := hp.plus.hk.trans hp.plus.at_b.2
  have he : exp ((tuned h).logTarget r) = multiplier h*x/y := by
    rw [Plan.logTarget,show log x - _ + _ - (log y - _) =
      (tuned h).logGain + log x - log y by ring,exp_sub,exp_add,gain_eq H.hm,
      exp_log hx,exp_log hy]
  have hh := H.hh
  have hr := hp.hr.1
  refine ⟨r*y/(x*h^5),by positivity,?_⟩
  change deriv (fun s => model h s / h^5) r = _
  rw [((model_deriv hh hp.hr).div_const (h^5)).deriv,he]
  change r * (multiplier h-y/x)/h^5 = _
  field_simp

lemma Chosen.log_sign (H : Chosen h k) (hd : Directed h) (i : Fin 3)
    (hr : r ∈ Icc (left i) (right i)) : direction i ((tuned h).logTarget r) := by
  obtain ⟨a,ha,he⟩ := H.sign_relation (H.ready _ (window_band i hr))
  have hs := hd i r hr
  rw [he] at hs
  unfold direction at *
  split_ifs at * with hi
  · exact (one_lt_exp_iff).mp (sub_pos.mp (pos_of_mul_pos_left hs ha.le))
  · exact (exp_lt_one_iff).mp (sub_neg.mp (neg_of_mul_neg_left hs ha.le))

theorem Chosen.signed_total (H : Chosen h k) (hd : Directed h) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ i : Fin 3, ∀ r ∈ Icc (left i) (right i),
      direction i ((tuned h).total k ρ r) := by
  refine eventually_all.mpr fun i => compact_uniform isCompact_Icc fun r hr => ?_
  have p := H.ready r (window_band i hr)
  exact (H.log_sign hd i hr).tendsto (p.total_limit tendsto_fst (tendsto_snd.mono_right nhdsWithin_le_nhds))

def Pattern (F : QuadField) (Γ : Fin 3 → Orbit) : Prop :=
  IsAttracting F (Γ 0) ∧ IsRepelling F (Γ 1) ∧ IsAttracting F (Γ 2)

variable {t : Fin 3 → ℝ}

lemma ThreeShots.multiplier_eq (H : ThreeShots h k ρ t) (i : Fin 3) :
    floquetMultiplier (back ((tuned h).field ρ)) (images h k ρ t i) =
      exp ((tuned h).total k ρ (t i)) := by
  obtain ⟨hs,_,γ,L,hmin,_,he⟩ := Ride.closed ((H.trip i).closed (H.closed i)) (H.trip i).marked
  rw [Plan.closed_cost hmin hs] at he
  rw [back,images,QuadField.floquetMultiplier_pushforward (mul_pos two_pos lam_pos),
    floquetMultiplier_eq_exp_integral_div hmin,he]

lemma ThreeShots.stability (H : ThreeShots h k ρ t)
    (hs : ∀ i : Fin 3, ∀ r ∈ Icc (left i) (right i), direction i ((tuned h).total k ρ r)) :
    Pattern (back ((tuned h).field ρ)) (images h k ρ t) := by
  have he (i : Fin 3) := hs i (t i) (Ioo_subset_Icc_self (H.inside i))
  unfold Pattern IsAttracting IsRepelling
  rw [H.multiplier_eq,H.multiplier_eq,H.multiplier_eq]
  exact ⟨⟨exp_pos _,exp_lt_one_iff.mpr (he 0)⟩,one_lt_exp_iff.mpr (he 1),
    exp_pos _,exp_lt_one_iff.mpr (he 2)⟩

theorem signed_attainment (U : Set QuadField) (hU : U ∈ 𝓝 base) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ k, Chosen h k ∧
      ∀ᶠ ρ in 𝓝[>] (0:ℝ), back ((tuned h).field ρ) ∈ U ∧
        Signed ((tuned h).shoot k ρ) ∧ ∃ t : Fin 3 → ℝ, ThreeShots h k ρ t ∧
          (∀ i, distanceToGraphic (images h k ρ t i) < δ) ∧
          Pattern (back ((tuned h).field ρ)) (images h k ρ t) := by
  filter_upwards [attain_family U hU δ hδ,model_direction] with h ha hd
  obtain ⟨k,H,hr⟩ := ha
  refine ⟨k,H,?_⟩
  filter_upwards [hr,H.signed_shots hd,H.signed_total hd] with ρ hρ hs ht
  obtain ⟨hF,t,h₁,h₂⟩ := hρ
  exact ⟨hF,hs,t,h₁,h₂,h₁.stability ht⟩

end I41.Lower
