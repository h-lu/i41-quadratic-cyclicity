module

public import I41.Lower.OuterEquation

@[expose] public section

/-! Passage to the exact affine outer limit with moving sections. -/
noncomputable section
open Set Filter Topology Real Function MeasureTheory
namespace I41.Lower.Plan
open Line

variable {α : Type*} {l : Filter α} {d : Plan}
  {r p q h : α → ℝ} {a b ρ u t y : ℝ}

structure Approach (d : Plan) (l : Filter α) (r p q h : α → ℝ) (u : ℝ) : Prop where
  hc : 1 < d.c
  neg : u < 0
  neg' : d.transfer u < 0
  small : Tendsto r l (𝓝 0)
  left : Tendsto p l (𝓝 (-1))
  right : Tendsto q l (𝓝 1)
  init : Tendsto h l (𝓝 u)
  span : ∀ᶠ i in l, Span (r i) (p i) (q i)

namespace Approach

lemma comp (H : d.Approach l r p q h u) {β : Type*} {m : Filter β} {j : β → α}
    (hj : Tendsto j m l) : d.Approach m (r ∘ j) (p ∘ j) (q ∘ j) (h ∘ j) u :=
  ⟨H.hc,H.neg,H.neg',H.small.comp hj,H.left.comp hj,H.right.comp hj,H.init.comp hj,hj.eventually H.span⟩

lemma bound (H : d.Approach l r p q h u) {v : α → ℝ} (hv : ∀ᶠ i in l, v i ∈ T) :
    ∀ᶠ i in l, r i*X (mix (p i) (q i) (v i)) ∈ Icc (-3:ℝ) 3 :=
  (H.span.and hv).mono fun _ hh => hh.1.bound hh.2

lemma compatible (H : d.Approach l r p q h u) (ht : t ∈ T)
    (hs : mix (-1) 1 t ∈ openI ∨ y < 0) :
    Compatible l (fun i => d.transport (r i) (p i) (q i)) (d.transport 0 (-1) 1) (t,y) := by
  let m := l ×ˢ 𝓝[T ×ˢ (univ : Set ℝ)] (t,y)
  have hi : Tendsto (Prod.fst : α × Plane → α) m l := tendsto_fst
  have hj : Tendsto (Prod.snd : α × Plane → Plane) m (𝓝[T ×ˢ (univ : Set ℝ)] (t,y)) := tendsto_snd
  have hj' := hj.mono_right nhdsWithin_le_nhds
  have hv : ∀ᶠ i in m, i.2.1 ∈ T := (hj.eventually self_mem_nhdsWithin).mono fun _ hh => hh.1
  have H' := H.comp hi
  have hx := mix_limit H'.left H'.right hj'.fst_nhds
  obtain ⟨hg,hd,_⟩ := d.outer_limits H.hc H'.small hx hj'.snd_nhds (mix_mem ht) hs
    (H'.bound hv)
  constructor
  · filter_upwards [H'.span,hv,hg] with i hspan hv' hg'
    exact transport_nice (hspan.inside hv') hg'
  · simp only [transport,zero_mul]
    exact (H'.right.sub H'.left).mul hd

lemma safe (H : d.Approach l r p q h u) (ht : t ∈ T) :
    mix (-1) 1 t ∈ openI ∨ d.outsideLimit u t < 0 := by
  rcases ht.1.eq_or_lt with h₁|h₁
  · right
    rw [← h₁,outsideLimit,mix_left,d.full_left]
    exact H.neg
  rcases ht.2.eq_or_lt with h₂|h₂
  · right
    rw [h₂,outsideLimit,mix_right,d.full_right H.hc]
    exact H.neg'
  exact Or.inl (mix_open ⟨h₁,h₂⟩)

lemma tracks (H : d.Approach l r p q h u) :
    Tracks l (fun i => d.transport (r i) (p i) (q i)) h (d.outsideLimit u) := by
  obtain ⟨C,hC⟩ := d.transport_limit_lip H.hc
  apply tracking_global (d.limit_sol H.hc u) hC (d.transport_limit_cont H.hc).continuousOn H.init
  intro t ht
  have hj : Tendsto (fun a : Plane => a)
      (𝓝[T ×ˢ (univ : Set ℝ)] (t,d.outsideLimit u t)) (𝓝 (t,d.outsideLimit u t)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hT : ∀ᶠ q in 𝓝[T ×ˢ (univ : Set ℝ)] (t,d.outsideLimit u t), q.1 ∈ T :=
    (eventually_mem_nhdsWithin).mono fun _ hx => hx.1
  rcases H.safe ht with h₁|h₂
  · have hm := mix_limit (tendsto_const_nhds (x := (-1:ℝ))) (tendsto_const_nhds (x := (1:ℝ)))
      hj.fst_nhds
    filter_upwards [hT,hm.eventually (isOpen_Ioo.mem_nhds h₁)] with p ht' hi
    exact H.compatible ht' (Or.inl hi)
  · filter_upwards [hT,hj.snd_nhds.eventually_lt_const h₂] with p ht' hi
    exact H.compatible ht' (Or.inr hi)

lemma endpoint (H : d.Approach l r p q h u) :
    Tendsto (fun i => d.outside (r i) (p i) (q i) (h i) 1) l (𝓝 (d.transfer u)) := by
  have hx := H.tracks.at_time one_T
  rw [outsideLimit,mix_right,d.full_right H.hc] at hx
  exact hx

lemma moving (H : d.Approach l r p q h u) {v : α → ℝ}
    (hv : Tendsto v l (𝓝[T] t)) (ht : t ∈ T) :
    Tendsto (fun i => d.outside (r i) (p i) (q i) (h i) (v i)) l
      (𝓝 (d.outsideLimit u t)) :=
  H.tracks.moving (d.outside_cont H.hc u).continuousOn tendsto_id hv ht

lemma along (H : d.Approach l r p q h u) {v : α → ℝ}
    (hv : Tendsto v l (𝓝[T] t)) (ht : t ∈ T) :
    (∀ᶠ i in l, d.Regular (r i) (mix (p i) (q i) (v i))
      (r i*X (mix (p i) (q i) (v i))) (d.outside (r i) (p i) (q i) (h i) (v i))) ∧
    Tendsto (fun i => d.outsideDensity (r i) (p i) (q i) (h i) (v i)) l
      (𝓝 (d.densityLimit u t)) := by
  have hx := mix_limit H.left H.right (hv.mono_right nhdsWithin_le_nhds)
  obtain ⟨hg,_,htoll⟩ := d.outer_limits H.hc H.small hx (H.moving hv ht)
    (mix_mem ht) (H.safe ht) (H.bound (hv.eventually self_mem_nhdsWithin))
  exact ⟨hg,(H.right.sub H.left).mul htoll⟩

lemma crossing (H : d.Approach l r p q h u) :
    ∀ᶠ i in l, d.Crossing (r i) (p i) (q i) (h i) := by
  have hg : ∀ᶠ i in l, ∀ t ∈ T, d.Regular (r i) (mix (p i) (q i) t)
      (r i*X (mix (p i) (q i) t)) (d.outside (r i) (p i) (q i) (h i) t) := by
    refine compact_uniform isCompact_Icc fun t ht => ?_
    exact ((H.comp tendsto_fst).along tendsto_snd ht).1
  filter_upwards [H.span,H.tracks.regular,hg] with i hi hj hk
  exact ⟨hi,hj,hk⟩

end Approach

lemma Crossing.density_continuous (H : d.Crossing ρ a b u) :
    ContinuousOn (d.outsideDensity ρ a b u) T := by
  intro t ht
  have hx := (mix_deriv a b t).continuousAt.continuousWithinAt (s := T)
  have hv := ((smooth_X (H.span.inside ht)).continuousAt.tendsto.comp hx.tendsto).const_mul ρ
  have hr := tendsto_const_nhds (x := ρ) (f := 𝓝[T] t)
  have hg := regular_limits (H.good t ht) hr hx.tendsto hv (H.solution.cont t ht).tendsto
  exact hg.2.2.const_mul (b-a)

lemma Approach.integral [l.IsCountablyGenerated] (H : d.Approach l r p q h u) :
    Tendsto (fun i => d.outsideIntegral (r i) (p i) (q i) (h i)) l (𝓝 d.logGain) := by
  let F := fun i => d.outsideDensity (r i) (p i) (q i) (h i)
  have hl : ∀ t ∈ T, Tendsto (fun v : α × ℝ => F v.1 v.2) (l ×ˢ 𝓝[T] t)
      (𝓝 (d.densityLimit u t)) := fun _ ht =>
    ((H.comp tendsto_fst).along tendsto_snd ht).2
  obtain ⟨M,hM⟩ := compact_bound (d.density_cont H.hc u).continuousOn hl
  rw [← d.density_integral H.hc u]
  exact unit_dominated (F := F) (H.crossing.mono fun _ hi => hi.density_continuous) hM
    (Eventually.of_forall fun _ ht => (H.along (tendsto_const_nhdsWithin ht) ht).2)


lemma regular_compatible {t y : ℝ}
    (hg : d.Regular ρ (mix a b t) (ρ*X (mix a b t)) y)
    (ht : mix a b t ∈ openI)
    (hr : Tendsto r l (𝓝 ρ)) (hp : Tendsto p l (𝓝 a)) (hq : Tendsto q l (𝓝 b)) :
    Compatible l (fun i => d.transport (r i) (p i) (q i)) (d.transport ρ a b) (t,y) := by
  let m := l ×ˢ 𝓝[T ×ˢ (univ : Set ℝ)] (t,y)
  have hi : Tendsto (Prod.fst : α × Plane → α) m l := tendsto_fst
  have hj : Tendsto (Prod.snd : α × Plane → Plane) m (𝓝 (t,y)) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hx := mix_limit (hp.comp hi) (hq.comp hi) hj.fst_nhds
  have hv := (hr.comp hi).mul ((smooth_X ht).continuousAt.tendsto.comp hx)
  obtain ⟨he,hd,_⟩ := regular_limits hg (hr.comp hi) hx hv hj.snd_nhds
  refine ⟨?_,((hq.comp hi).sub (hp.comp hi)).mul hd⟩
  filter_upwards [he,hx.eventually (isOpen_Ioo.mem_nhds ht)] with i hi hx'
  exact transport_nice hx' hi

lemma Crossing.continuous_tracks (H : d.Crossing ρ a b u) (hr : Tendsto r l (𝓝 ρ))
    (hp : Tendsto p l (𝓝 a)) (hq : Tendsto q l (𝓝 b)) (hh : Tendsto h l (𝓝 u)) :
    Tracks l (fun i => d.transport (r i) (p i) (q i)) h (d.outside ρ a b u) := by
  apply tracking_regular H.solution hh
  intro t ht
  have hj : Tendsto (fun p : Plane => p)
      (𝓝[T ×ˢ (univ : Set ℝ)] (t,d.outside ρ a b u t)) (𝓝 (t,d.outside ρ a b u t)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hx := mix_limit (tendsto_const_nhds (x := a)) (tendsto_const_nhds (x := b)) hj.fst_nhds
  have hm := H.span.inside ht
  have hv := ((smooth_X hm).continuousAt.tendsto.comp hx).const_mul ρ
  have hg := (regular_limits (H.good t ht) tendsto_const_nhds hx hv hj.snd_nhds).1
  filter_upwards [hg,hx.eventually (isOpen_Ioo.mem_nhds hm)] with i hi hx'
  exact regular_compatible hi hx' hr hp hq


end I41.Lower.Plan
