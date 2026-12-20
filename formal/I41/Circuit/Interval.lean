module

public import I41.Circuit.Smooth

@[expose] public section

/-! The maximal input interval, the minimum speed and fixed nested windows.
All statements use the same passage on the whole block. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Circuit
open Lower

def threshold (b : Block) (θ : Params) := sInf {h | Through b θ h}

def sigma (b : Block) (θ : Params) (h : ℝ) :=
  sInf ((fun t => D θ (b.x t) (path b θ h t)) '' T)

def gamma (θ : Params) := (-1+√(1-4*θ 4))/2
def H (b : Block) (θ : Params) (h : ℝ) := height b θ (gamma θ) h

variable {b : Block} {θ : Params} {a c : ℝ}

lemma threshold_nonneg (g : Good b θ) : 0 ≤ threshold b θ :=
  le_csInf ⟨b.top,top_through g⟩ fun _ h => h.1.1.le

lemma Through.above (p : Through b θ a) (g : Good b θ) : threshold b θ < a := by
  have he := (p.graph g).open_input.filter_mono (nhdsWithin_le_nhds (s := Iio a))
  obtain ⟨h,hh,hlt⟩ := (he.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  have hm : Through b θ h := (through_iff_graph g).mpr ⟨(show h < a from hlt).le.trans p.1.2,hh⟩
  exact lt_of_le_of_lt (csInf_le (show BddBelow {h | Through b θ h} from
    ⟨0,fun _ h => h.1.1.le⟩) hm) hlt

theorem through_interval (g : Good b θ) :
    {h | Through b θ h} = Ioc (threshold b θ) b.top := by
  ext a
  refine ⟨fun h => ⟨Through.above h g,h.1.2⟩,fun h => ?_⟩
  obtain ⟨x,hx,hxa⟩ := exists_lt_of_csInf_lt
    (show {h | Through b θ h}.Nonempty from ⟨b.top,top_through g⟩) h.1
  exact Through.up g hx hxa.le h.2

lemma Through.min_speed (p : Through b θ a) (g : Good b θ) :
    (∃ t ∈ T, sigma b θ a = D θ (b.x t) (path b θ a t)) ∧
    ∀ t ∈ T, sigma b θ a ≤ D θ (b.x t) (path b θ a t) := by
  have hc : ContinuousOn (fun t => D θ (b.x t) (path b θ a t)) T := by
    have := (p.graph g).cont
    unfold D M ell Block.x
    fun_prop
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0,zero_T⟩ hc
  have hm : IsLeast ((fun t => D θ (b.x t) (path b θ a t)) '' T)
      (D θ (b.x s) (path b θ a s)) := by
    refine ⟨⟨s,hs,rfl⟩,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact hmin ht
  exact ⟨⟨s,hs,hm.csInf_eq⟩,fun t ht => hm.csInf_eq.le.trans (hmin ht)⟩

lemma Through.sigma_pos (p : Through b θ a) (g : Good b θ) : 0 < sigma b θ a := by
  obtain ⟨s,hs,he⟩ := (p.min_speed g).1
  rw [he]
  exact (p.graph g).speed s hs

lemma sigma_strict (g : Good b θ) : StrictMonoOn (sigma b θ) {h | Through b θ h} := by
  intro x hx y hy hxy
  obtain ⟨s,hs,he⟩ := (Through.min_speed hy g).1
  rw [he]
  exact ((Through.min_speed hx g).2 s hs).trans_lt ((g.D_strict (b.x_mem hs))
    (ordered (Through.graph hx g).regular (Through.graph hy g).regular hxy hs))

lemma gamma_near (b : Block) : ∀ᶠ θ in 𝓝 center, gamma θ ∈ b.span := by
  have hc : Continuous gamma := by unfold gamma; fun_prop
  have he : gamma center = 0 := by simp [gamma,center]
  exact hc.continuousAt.tendsto.eventually (eventually_mem_set.mpr
    (show b.span ∈ 𝓝 (gamma center) by rw [he]; exact Icc_mem_nhds (neg_lt_zero.mpr b.δpos) b.δpos))

/-- The interior closed window lies strictly inside the enlarged one.
The lower endpoint of the enlarged window is separated from the equator. -/
structure Face (b : Block) where
  lo : ℝ
  l : ℝ
  r : ℝ
  hi : ℝ
  lo_pos : 0 < lo
  outer_left : lo < l
  left : l < zΓ b.δ
  right : zΓ b.δ < r
  outer_right : r < hi
  hi_lt : hi < b.top/2

def Face.core (k : Face b) := Icc k.l k.r
def Face.big (k : Face b) := Icc k.lo k.hi
def Face.inside (k : Face b) := Ioo k.lo k.hi

lemma Face.big_interior (k : Face b) : interior k.big = k.inside := interior_Icc
lemma Face.core_sub (k : Face b) : k.core ⊆ k.inside := Icc_subset_Ioo k.outer_left k.outer_right
lemma Face.central (k : Face b) : zΓ b.δ ∈ interior k.core := by
  rw [Face.core,interior_Icc]
  exact ⟨k.left,k.right⟩

structure Windows (b : Block) where
  plus : Face b
  minus : Face b

def W (k : Windows b) (θ : Params) : Set ℝ :=
  {h | Through b θ h ∧ h ∈ k.plus.inside ∧ exitHeight b θ h ∈ k.minus.inside}

def clipped (k : Windows b) (θ : Params) (d h₀ : ℝ) : Set ℝ :=
  {h ∈ W k θ | sigma b θ h < d ∧ H b θ h ∈ Ioo 0 h₀}

variable (k : Windows b)

lemma W_open (g : Good b θ) : IsOpen (W k θ) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,h₁,h₂⟩
  have hd := (hx.exit_smooth g).continuousAt
  have ht : x < b.top := h₁.2.trans (k.plus.hi_lt.trans (half_lt_self b.top_pos))
  have hp : ∀ᶠ a in 𝓝 x, a ∈ k.plus.inside := isOpen_Ioo.mem_nhds h₁
  have hm : ∀ᶠ a in 𝓝 x, exitHeight b θ a ∈ k.minus.inside :=
    hd.tendsto.eventually (isOpen_Ioo.mem_nhds h₂)
  filter_upwards [Ioo_mem_nhds (hx.above g) ht,hp,hm] with a ha h₃ h₄
  exact ⟨(show a ∈ {h | Through b θ h} by rw [through_interval g]; exact ⟨ha.1,ha.2.le⟩),h₃,h₄⟩

lemma W_interval (g : Good b θ) : OrdConnected (W k θ) := by
  refine ⟨?_⟩
  rintro x ⟨hx,h₁,h₂⟩ y ⟨hy,h₃,h₄⟩ z hz
  have h := (through_ordConnected g).out hx hy hz
  exact ⟨h,ordConnected_Ioo.out h₁ h₃ hz,ordConnected_Ioo.out h₂ h₄
    ⟨(exit_strict g).monotoneOn hx h hz.1,(exit_strict g).monotoneOn h hy hz.2⟩⟩

lemma clipped_interval (g : Good b θ) (hγ : gamma θ ∈ b.span) (d h₀ : ℝ) :
    OrdConnected (clipped k θ d h₀) := by
  refine ⟨?_⟩
  rintro x ⟨hx,_,h₁⟩ y ⟨hy,h₂,h₃⟩ z hz
  have h := (W_interval k g).out hx hy hz
  exact ⟨h,((sigma_strict g).monotoneOn h.1 hy.1 hz.2).trans_lt h₂,ordConnected_Ioo.out h₁ h₃
    ⟨(height_strict g hγ).monotoneOn hx.1 h.1 hz.1,(height_strict g hγ).monotoneOn h.1 hy.1 hz.2⟩⟩



lemma Block.zΓ_lower (b : Block) : b.δ^2 / 4 < zΓ b.δ := by
  have hu : b.top ≤ b.δ := by unfold Block.top; nlinarith [b.κsmall,b.δpos]
  have hl : zΓ b.δ < 1 := by linarith [b.zΓ_lt,b.small]
  nlinarith [zΓ_pos b.δpos.ne',zΓ_eq b.δ]

def referenceFace (b : Block) : Face b where
  lo := b.δ^2/4
  l := (b.δ^2/4+zΓ b.δ)/2
  r := (3*zΓ b.δ+b.top/2)/4
  hi := (zΓ b.δ+b.top/2)/2
  lo_pos := by have := b.δpos; positivity
  outer_left := by linarith [b.zΓ_lower]
  left := by linarith [b.zΓ_lower]
  right := by linarith [b.zΓ_lt]
  outer_right := by linarith [b.zΓ_lt]
  hi_lt := by linarith [b.zΓ_lt]

def referenceWindows (b : Block) : Windows b := ⟨referenceFace b,referenceFace b⟩

/-- Lower bounds on the enlarged sections, with margins independent of θ. -/
def Sections (k : Windows b) (θ : Params) (ε : ℝ) :=
  (∀ z ∈ k.plus.big, ε < z ∧ ε < D θ b.δ z) ∧
  (∀ z ∈ k.minus.big, ε < z ∧ ε < D θ (-b.δ) z)

lemma sections_near (b : Block) :
    ∃ ε > 0, ∀ᶠ θ in 𝓝 center, Sections (referenceWindows b) θ ε := by
  let ε := b.δ^2/16
  have he : 0 < ε := by have := b.δpos; unfold ε; positivity
  have hm : M center (-b.δ) > -ε := by
    simp [M,center,ε]
    nlinarith [b.δpos,mul_le_mul_of_nonneg_right b.small (sq_nonneg b.δ)]
  have hc : Continuous (fun θ => M θ (-b.δ)) := by unfold M; fun_prop
  refine ⟨ε,he,?_⟩
  filter_upwards [good_near b,hc.continuousAt.tendsto.eventually_const_lt hm] with θ g ht
  have hz0 : ∀ z ∈ (referenceFace b).big, 4*ε ≤ z := by
    intro z hz
    have h : b.δ^2/4 ≤ z := hz.1
    unfold ε
    linarith
  constructor
  · intro z hz
    have hh := hz0 z hz
    refine ⟨by linarith,?_⟩
    unfold D
    nlinarith [(g.high b.δ b.span_right).1,g.right]
  · intro z hz
    have hh := hz0 z hz
    refine ⟨by linarith,?_⟩
    unfold D
    nlinarith [(g.high (-b.δ) b.span_left).1]

/-- v4 Lemma 2.2 in the through-input convention of Definition 2.1. -/
theorem passage_order (b : Block) :
    ∀ᶠ θ in 𝓝 center,
      (∀ h ∈ Ioc 0 b.top, ∀ L v z, Passage b θ h L v z →
        (∀ t ∈ Icc 0 L, 0 < D θ (v t) (z t) ∧ height b θ (v t) h = z t) ∧
        StrictAntiOn v (Icc 0 L) ∧ exitHeight b θ h = z L) ∧
      (0 ≤ threshold b θ ∧ threshold b θ < b.top ∧
        {h | Through b θ h} = Ioc (threshold b θ) b.top) ∧
      (∀ h, Through b θ h → (∀ x ∈ b.span, 0 < deriv (height b θ x) h) ∧
        ContDiffAt ℝ (⊤ : ℕ∞) (exitHeight b θ) h ∧ 0 < deriv (exitHeight b θ) h) ∧
      StrictMonoOn (exitHeight b θ) {h | Through b θ h} ∧
      StrictMonoOn (sigma b θ) {h | Through b θ h} ∧
      ∀ k : Windows b, IsOpen (W k θ) ∧ OrdConnected (W k θ) ∧
        ∀ d h₀, OrdConnected (clipped k θ d h₀) := by
  filter_upwards [good_near b,gamma_near b] with θ g hγ
  exact ⟨fun _ h _ _ _ p => ⟨fun _ ht => ⟨p.D_pos g h.1 ht,p.height_eq g h.1 ht⟩,
    p.strict g h.1,p.exit_eq g h.1⟩,
    ⟨threshold_nonneg g,(top_through g).above g,through_interval g⟩,
    fun _ p => ⟨fun _ hx => p.height_deriv_pos g hx,p.exit_smooth g,p.exit_deriv_pos g⟩,
    exit_strict g,sigma_strict g,fun w => ⟨W_open w g,W_interval w g,clipped_interval w g hγ⟩⟩


end I41.Circuit
