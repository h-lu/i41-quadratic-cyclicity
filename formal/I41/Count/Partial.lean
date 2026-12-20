module

public import I41.Count.Joint

@[expose] public section

/-! Differential calculus for local smooth extensions. Only interior
times use mixed second derivatives. At endpoints the parameter derivatives
are obtained from the smooth extensions along the slice of constant time. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count

abbrev Family := ℝ → ℝ → ℝ
def dh (y : Family) (t h : ℝ) := deriv (y t) h
def dt (y : Family) (t h : ℝ) := deriv (fun x => y x h) t
def along (r : ℝ → ℝ) (y : Family) (t h : ℝ) := r h*dh y t h

variable {y z : Family} {t h : ℝ} {I : Set ℝ}

lemma partial_h {F : Plane → ℝ} (hc : DifferentiableAt ℝ F (t,h)) :
    HasDerivAt (fun x => F (t,x)) (fderiv ℝ F (t,h) (0,1)) h :=
  hc.hasFDerivAt.comp_hasDerivAt h ((hasDerivAt_const h t).prodMk (hasDerivAt_id' h))

lemma partial_t {F : Plane → ℝ} (hc : DifferentiableAt ℝ F (t,h)) :
    HasDerivAt (fun x => F (x,h)) (fderiv ℝ F (t,h) (1,0)) t :=
  hc.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t h))

lemma commute_partials (hc : ContDiffAt ℝ (⊤ : ℕ∞) (uncurry y) (t,h)) :
    HasDerivAt (fun x => dh y x h) (dh (dt y) t h) t := by
  let F := uncurry y
  have hc₂ : ContDiffAt ℝ 2 F (t,h) := hc.of_le (by simp)
  have hd := (hc₂.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he : (fun x => dh y x h) =ᶠ[𝓝 t] fun x => fderiv ℝ F (x,h) (0,1) := by
    filter_upwards [(show ContinuousAt (fun x => (x,h)) t by fun_prop).tendsto.eventually
      (hc₂.eventually (by simp))] with x hx
    exact (partial_h (hx.differentiableAt (by norm_num))).deriv
  have he' : (fun x => dt y t x) =ᶠ[𝓝 h] fun x => fderiv ℝ F (t,x) (1,0) := by
    filter_upwards [(show ContinuousAt (fun x => (t,x)) h by fun_prop).tendsto.eventually
      (hc₂.eventually (by simp))] with x hx
    exact (partial_t (hx.differentiableAt (by norm_num))).deriv
  have ht := hd.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t h))
  have hh := hd.hasFDerivAt.comp_hasDerivAt h
    ((hasDerivAt_const h t).prodMk (hasDerivAt_id' h))
  have h₁ := (ht.clm_apply (hasDerivAt_const t ((0,1) : Plane))).congr_of_eventuallyEq he
  have h₂ := (hh.clm_apply (hasDerivAt_const h ((1,0) : Plane))).congr_of_eventuallyEq he'
  have hs := hc₂.isSymmSndFDerivAt (by norm_num)
  refine h₁.congr_deriv ?_
  unfold dh
  rw [h₂.deriv]
  simpa using hs (1,0) (0,1)

namespace Joint

lemma smooth (p : Joint I y t h) (ht : t ∈ I) : ContDiffAt ℝ (⊤ : ℕ∞) (y t) h := by
  obtain ⟨F,hc,he⟩ := p
  have hi : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => (t,x)) h := by fun_prop
  exact (hc.comp h hi).congr_of_eventuallyEq
    ((hi.continuousAt.tendsto.eventually he).mono fun _ hx => hx ht)

lemma cont (p : Joint I y t h) (ht : t ∈ I) : ContinuousWithinAt (fun x => y x h) I t := by
  obtain ⟨F,hc,he⟩ := p
  have hi : ContinuousAt (fun x => (x,h)) t := by fun_prop
  have h₁ := hi.tendsto.eventually he
  have heq : (fun x => y x h) =ᶠ[𝓝[I] t] fun x => F (x,h) := by
    filter_upwards [h₁.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx hx'
    exact hx hx'
  exact (hc.continuousAt.comp (f := fun x => (x,h)) hi).continuousWithinAt.congr_of_eventuallyEq heq
    (he.self_of_nhds ht)

lemma joint_interior (p : Joint I y t h) (ht : t ∈ interior I) :
    ContDiffAt ℝ (⊤ : ℕ∞) (uncurry y) (t,h) := by
  obtain ⟨F,hc,he⟩ := p
  exact hc.congr_of_eventuallyEq ((he.and
    ((continuousAt_fst (p := (t,h))).tendsto.eventually
      (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp ht)))).mono fun _ hq => hq.1 hq.2)

lemma param (p : Joint I y t h) : Joint I (dh y) t h := by
  obtain ⟨F,hc,he⟩ := p
  have hd := (hc.of_le (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).eventually (by simp)
  refine ⟨fun q => fderiv ℝ F q (0,1),
    (hc.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const,?_⟩
  filter_upwards [hd,eventually_eventually_nhds.mpr he] with q hq hh
  intro ht
  have hi : ContinuousAt (fun x => (q.1,x)) q.2 := by fun_prop
  have heq : y q.1 =ᶠ[𝓝 q.2] fun x => F (q.1,x) :=
    (hi.tendsto.eventually hh).mono fun _ hx => hx ht
  exact heq.deriv_eq.trans (partial_h (hq.differentiableAt one_ne_zero)).deriv

lemma time_param (p : Joint I y t h) (ht : t ∈ interior I) {y' : ℝ → ℝ}
    (hd : ∀ᶠ x in 𝓝 h, HasDerivAt (fun u => y u x) (y' x) t) :
    HasDerivAt (fun u => dh y u h) (deriv y' h) t := by
  have heq : dt y t =ᶠ[𝓝 h] y' := hd.mono fun _ hx => hx.deriv
  exact (commute_partials (p.joint_interior ht)).congr_deriv heq.deriv_eq

lemma time_along (p : Joint I y t h) (ht : t ∈ interior I) (r : ℝ → ℝ) {y' : ℝ → ℝ}
    (hd : ∀ᶠ x in 𝓝 h, HasDerivAt (fun u => y u x) (y' x) t) :
    HasDerivAt (fun u => along r y u h) (r h*deriv y' h) t :=
  (p.time_param ht hd).const_mul _

end Joint

namespace Joint

lemma add (p : Joint I y t h) (q : Joint I z t h) :
    Joint I (fun t h => y t h+z t h) t h := by
  obtain ⟨F,hF,he⟩ := p
  obtain ⟨G,hG,hg⟩ := q
  exact ⟨fun w => F w+G w,hF.add hG,(he.and hg).mono fun _ h ht =>
    congrArg₂ (·+·) (h.1 ht) (h.2 ht)⟩

lemma mul (p : Joint I y t h) (q : Joint I z t h) :
    Joint I (fun t h => y t h*z t h) t h := by
  obtain ⟨F,hF,he⟩ := p
  obtain ⟨G,hG,hg⟩ := q
  exact ⟨fun w => F w*G w,hF.mul hG,(he.and hg).mono fun _ h ht =>
    congrArg₂ (·*·) (h.1 ht) (h.2 ht)⟩

lemma sub (p : Joint I y t h) (q : Joint I z t h) :
    Joint I (fun t h => y t h-z t h) t h := by
  obtain ⟨F,hF,he⟩ := p
  obtain ⟨G,hG,hg⟩ := q
  exact ⟨fun w => F w-G w,hF.sub hG,(he.and hg).mono fun _ h ht =>
    congrArg₂ (·-·) (h.1 ht) (h.2 ht)⟩

lemma neg (p : Joint I y t h) : Joint I (fun t h => -y t h) t h := by
  obtain ⟨F,hF,he⟩ := p
  exact ⟨fun w => -F w,hF.neg,he.mono fun _ h ht => congrArg Neg.neg (h ht)⟩

lemma log (p : Joint I y t h) (ht : t ∈ I) (hn : y t h ≠ 0) :
    Joint I (fun t h => Real.log (y t h)) t h := by
  obtain ⟨F,hF,he⟩ := p
  have h₀ : F (t,h) ≠ 0 := (he.self_of_nhds ht) ▸ hn
  exact ⟨fun w => Real.log (F w),hF.log h₀,he.mono fun _ h ht => congrArg Real.log (h ht)⟩

lemma left {r : ℝ → ℝ} (p : ContDiffAt ℝ (⊤ : ℕ∞) r t) :
    Joint I (fun t _ => r t) t h :=
  ⟨fun q => r q.1,p.comp (t,h) contDiffAt_fst,Eventually.of_forall fun _ _ => rfl⟩

lemma right {r : ℝ → ℝ} (p : ContDiffAt ℝ (⊤ : ℕ∞) r h) :
    Joint I (fun _ h => r h) t h :=
  ⟨fun q => r q.2,p.comp (t,h) contDiffAt_snd,Eventually.of_forall fun _ _ => rfl⟩

lemma weighted (p : Joint I y t h) {r : ℝ → ℝ} (hr : ContDiffAt ℝ (⊤ : ℕ∞) r h) :
    Joint I (along r y) t h := (Joint.right hr).mul p.param

lemma reparam {I' : Set ℝ} {g : ℝ → ℝ} (p : Joint I y (g t) h)
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g t) (hm : MapsTo g I' I) :
    Joint I' (fun t h => y (g t) h) t h := by
  obtain ⟨F,hF,he⟩ := p
  have hi : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Plane => (g q.1,q.2)) (t,h) :=
    (hg.comp (t,h) contDiffAt_fst).prodMk contDiffAt_snd
  exact ⟨fun q => F (g q.1,q.2),hF.comp (t,h) hi,
    (hi.continuousAt.tendsto.eventually he).mono fun _ h ht => h (hm ht)⟩

end Joint

end I41.Count
