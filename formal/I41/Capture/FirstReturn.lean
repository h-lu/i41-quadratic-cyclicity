module

public import I41.Capture.Capture

@[expose] public section

/-! The return constructed by traversing the two blocks agrees locally
with the smooth first-return map on an affine transverse section. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41.Capture
open Circuit I41.Finite

lemma traverse_unique {F : QuadField} {Q S : Set Plane} {a c : Plane}
    {u : ℝ → Plane} {T : ℝ} (p : Traverse F Q a c) (hT : 0 < T)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt u (F.eval (u t)) t)
    (h₀ : u 0 = a) (hq : u T ∈ Q) (hs : c ∈ S)
    (hu : ∀ t ∈ Ioo 0 T, u t ∉ S) : u T = c := by
  obtain ⟨_,d,hd',γ,hγ,he,_,_,hD,hQ,_⟩ := p
  have heq (t : ℝ) (ht : t ∈ Icc 0 T) (ht' : t ∈ Icc 0 d) : u t = γ t :=
    quadField_ode_unique isPreconnected_Icc (left_mem_Icc.mpr ht.1)
      (fun s hs => (hd s ⟨hs.1,hs.2.trans ht.2⟩).hasDerivWithinAt)
      (fun s hs => (hD s ⟨hs.1,hs.2.trans ht'.2⟩).mono (Icc_subset_Icc le_rfl ht'.2))
      (h₀.trans hγ.symm) t (right_mem_Icc.mpr ht.1)
  rcases lt_trichotomy T d with h|rfl|h
  · exact (hQ _ ⟨hT,h⟩ ((heq T (right_mem_Icc.mpr hT.le) ⟨hT.le,h.le⟩) ▸ hq)).elim
  · exact (heq _ (right_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le)).trans he
  · have hu' := hu _ ⟨hd',h⟩
    rw [heq d ⟨hd'.le,h.le⟩ (right_mem_Icc.mpr hd'.le),he] at hu'
    exact (hu' hs).elim

def line (b : Block) (h s : ℝ) := affine b.δ h+s • (b.δ,1)
def coord (h t : ℝ) := 1/(h+t)-1/h
def inverse (h s : ℝ) := 1/(1/h+s)-h
def shift (f : ℝ → ℝ) (h t : ℝ) := f (h+t)-h

lemma coord_zero (h : ℝ) : coord h 0 = 0 := by simp [coord]
lemma inverse_zero (h : ℝ) : inverse h 0 = 0 := by simp [inverse]
lemma inverse_coord (h t : ℝ) : inverse h (coord h t) = t := by
  unfold inverse coord
  rw [add_sub_cancel,one_div,one_div,inv_inv,add_sub_cancel_left]

lemma line_coord (b : Block) (h t : ℝ) : line b h (coord h t) = affine b.δ (h+t) := by
  apply Prod.ext <;> simp only [line,coord,affine,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul] <;> ring

lemma line_injective (b : Block) (h : ℝ) : Injective (line b h) := by
  intro s t he
  simpa [line] using congrArg Prod.snd he

lemma coord_smooth {h t : ℝ} (hh : h+t ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (coord h) t := by
  unfold coord
  fun_prop (disch := exact hh)

lemma coord_d {h : ℝ} (hh : 0 < h) : deriv (coord h) 0 ≠ 0 := by
  have h₀ : h+0 ≠ 0 := by simpa using hh.ne'
  have hd : HasDerivAt (coord h) ((0*(h+0)-1*1)/(h+0)^2) 0 :=
    ((hasDerivAt_const (0:ℝ) (1:ℝ)).div ((hasDerivAt_id' (0:ℝ)).const_add h) h₀).sub_const _
  rw [hd.deriv]
  simp [hh.ne']

lemma inverse_smooth {h t : ℝ} (hh : 1/h+t ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (inverse h) t := by
  unfold inverse
  fun_prop (disch := exact hh)

variable {b : Block} {w : Windows b} {θ : Params} {Γ : Orbit} {B P τ : ℝ → ℝ} {h δ T : ℝ}

lemma ray_line (hh : affine b.δ h ∈ ray b) : ∀ᶠ s in 𝓝 (0:ℝ), line b h s ∈ ray b := by
  have hc : ContinuousAt (fun s => b.δ*(line b h s).1) 0 := by unfold line;fun_prop
  have hl : 3/2 < b.δ*(line b h 0).1 := by simpa [line] using hh.1
  filter_upwards [hc.tendsto.eventually_const_lt hl] with s hs
  refine ⟨hs,?_⟩
  simp only [line,affine,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma actual_germ (r : Return w θ B) (hh : h ∈ W w θ) (hf : back b θ B h = h)
    (p : IsFirstReturnMap (field θ) Γ (affine b.δ h) (b.δ,1) T P τ δ) :
    (fun t => coord h (shift (back b θ B) h t)) =ᶠ[𝓝 0] fun t => P (coord h t) := by
  obtain ⟨_,_,_,hδ,hP,_,h₀,_,hR⟩ := p
  let f := back b θ B
  let I := Ioo (-δ) δ
  have hi : I ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ
  have hj : Tendsto (fun t => h+t) (𝓝 0) (𝓝 h) := by
    simpa using (show ContinuousAt (fun t => h+t) (0:ℝ) by fun_prop).tendsto
  have hs : Tendsto (shift f h) (𝓝 0) (𝓝 0) := by
    have ht : Tendsto f (𝓝 h) (𝓝 h) := by simpa only [hf,f] using (r.smooth hh).continuousAt.tendsto
    unfold shift
    simpa only [comp_apply,sub_self] using (ht.comp hj).sub_const h
  have hc : Tendsto (coord h) (𝓝 0) (𝓝 0) := by
    have hn : h+0 ≠ 0 := by simpa using hh.1.1.1.ne'
    simpa only [coord_zero] using (coord_smooth hn).continuousAt.tendsto
  have hp : Tendsto P (𝓝 0) (𝓝 0) := by
    simpa only [h₀] using (hP.contDiffAt hi).continuousAt.tendsto
  filter_upwards [hj.eventually (eventually_mem_set.mpr ((W_open w r.good).mem_nhds hh)),
    hc.eventually (eventually_mem_set.mpr hi),(hp.comp hc).eventually (ray_line (r.starts hh)),
    (hc.comp hs).eventually (eventually_mem_set.mpr hi)] with t hw ht hm hu
  obtain ⟨u,hd,ha,he,ht₀,hq⟩ := hR (coord h t) ht
  have ha' : u 0 = affine b.δ (h+t) := ha.trans (line_coord b h t)
  have he' : u (τ (coord h t)) = line b h (P (coord h t)) := he
  have ht' : u (τ (coord h t)) ∈ ray b := he'.symm ▸ hm
  have hfinal : line b h (coord h (shift f h t)) = affine b.δ (f (h+t)) := by
    rw [line_coord,shift,add_sub_cancel]
  have hS : affine b.δ (f (h+t)) ∈ line b h '' I := ⟨_,hu,hfinal⟩
  have h := traverse_unique (r.traverse hw) ht₀ hd ha' ht' hS hq
  exact line_injective b _ (hfinal.trans (h.symm.trans he'))

lemma Located.first (p : Located w θ Γ) (r : Ready w θ B) (hh : h ∈ Hits w Γ) :
    ∃ T P τ δ, IsFirstReturnMap (field θ) Γ (affine b.δ h) (b.δ,1) T P τ δ ∧
      (fun t => coord h (shift (back b θ B) h t)) =ᶠ[𝓝 0] fun t => P (coord h t) := by
  obtain ⟨γ,T,hγ,h₀⟩ := (p.prime r hh).2
  obtain ⟨P,τ,δ,hP⟩ := exists_isFirstReturnMap h₀ hγ (face_transverse r.good (face_range hh.1).1).ne
  exact ⟨T,P,τ,δ,hP,actual_germ (p.actual r) (p.passage r hh).1 (p.fixed r hh) hP⟩

lemma germ_multiplicity {R : ℝ → ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (hc : ContDiffOn ℝ (⊤ : ℕ∞) P (Ioo (-δ) δ)) (hp : P 0 = 0) (hr : R 0 = 0)
    (he : (fun t => coord h (R t)) =ᶠ[𝓝 0] fun t => P (coord h t)) :
    returnMultiplicity R = returnMultiplicity P := by
  have h₀ : h+0 ≠ 0 := by simpa using hh.ne'
  have hi : Ioo (-δ) δ ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ
  have hd := (coord_smooth h₀).continuousAt
  have H : Tendsto (coord h) (𝓝 0) (𝓝 0) := by simpa only [coord_zero] using hd.tendsto
  have hP : Tendsto P (𝓝 0) (𝓝 0) := by simpa only [hp] using (hc.contDiffAt hi).continuousAt.tendsto
  have hq : ∀ᶠ t in 𝓝 (0:ℝ), h+t ≠ 0 :=
    (show ContinuousAt (fun t => h+t) 0 by fun_prop).eventually_ne h₀
  have hg : ∀ᶠ t in 𝓝 (0:ℝ), 1/h+t ≠ 0 :=
    (show ContinuousAt (fun t => 1/h+t) 0 by fun_prop).eventually_ne
      (by simpa using (one_div_pos.mpr hh).ne')
  have hR : R =ᶠ[𝓝 0] fun t => inverse h (P (coord h t)) := he.mono
    fun t ht => (inverse_coord h (R t)).symm.trans (congrArg (inverse h) ht)
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ),
      ContDiffAt ℝ (⊤ : ℕ∞) R t ∧ ContDiffAt ℝ (⊤ : ℕ∞) P t ∧
        ContDiffAt ℝ (⊤ : ℕ∞) (coord h) t := by
    filter_upwards [eventually_mem_set.mpr hi,hq,H.eventually (eventually_mem_set.mpr hi),
      (hP.comp H).eventually hg,eventually_eventually_nhds.mpr hR] with t ht ht₁ ht₂ ht₃ ht₄
    have hs := coord_smooth ht₁
    exact ⟨((inverse_smooth ht₃).comp t
      ((hc.contDiffAt (isOpen_Ioo.mem_nhds ht₂)).comp t hs)).congr_of_eventuallyEq ht₄,
      hc.contDiffAt (isOpen_Ioo.mem_nhds ht),hs⟩
  obtain ⟨r,hr',h⟩ := Metric.eventually_nhds_iff.mp hnear
  have h' (t : ℝ) (ht : t ∈ Ioo (-r) r) := h (show dist t (0:ℝ) < r by
    rw [Real.dist_eq,sub_zero,abs_lt];exact ht)
  exact returnMultiplicity_congr_conjugacy hr' (fun t ht => (h' t ht).1.contDiffWithinAt)
    (fun t ht => (h' t ht).2.1.contDiffWithinAt) (fun t ht => (h' t ht).2.2.contDiffWithinAt)
    hr hp (coord_zero _) (coord_d hh) he

theorem Located.multiplicity (p : Located w θ Γ) (r : Ready w θ B) (hh : h ∈ Hits w Γ) :
    limitCycleMultiplicity (field θ) Γ = returnMultiplicity (shift (back b θ B) h) := by
  obtain ⟨_,P,_,δ,hP,he⟩ := p.first r hh
  rw [limitCycleMultiplicity_eq_returnMultiplicity hP]
  obtain ⟨_,_,_,hδ,hc,_,hp,_⟩ := hP
  exact (germ_multiplicity (face_range hh.1).1 hδ hc hp (by simp [shift,p.fixed r hh]) he).symm

end I41.Capture
