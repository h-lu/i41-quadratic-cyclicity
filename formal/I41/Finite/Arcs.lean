module

public import I41.Finite.Traversal

@[expose] public section

/-! The two regular arcs are followed from their outer sections toward
the fixed inner faces. The right arc therefore runs backwards in time.
The domain also controls a transverse linear coefficient at the base. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41.Finite
open Circuit Lower

inductive Side
| left
| right

namespace Side

abbrev Param := Params × ℝ
abbrev Space := Param × Plane

variable (s : Side) (b : Block)

def v : ℝ := match s with
  | left => -b.δ
  | right => b.δ

def face : ℝ := match s with
  | left => -rad
  | right => rad

def len (z : ℝ) := X s.face - s.v b/z
def loc (z t : ℝ) := s.v b/z + s.len b z*t
def vertical (z : ℝ) := 1/z
def P (k : Param) (t y : ℝ) := ((field k.1).eval (s.loc b k.2 t,y)).1
def Q (k : Param) (t y : ℝ) := ((field k.1).eval (s.loc b k.2 t,y)).2
def rhs (k : Param) (t y : ℝ) := s.len b k.2*s.Q b k t y / s.P b k t y
def coeff (k : Param) (t y : ℝ) := 2*s.loc b k.2 t*s.len b k.2/s.P b k t y

def path (k : Param) := solve (s.rhs b k) (vertical k.2)
def output (θ : Params) (z : ℝ) := n θ s.face-s.path b (θ,z) 1

def mid (b : Block) : Param := (center,zΓ b.δ)
def Y (x : ℝ) := (x^2-1)/2
def basePath (t : ℝ) := Y (s.loc b (zΓ b.δ) t)

def accepts (C : ℝ) (q : Space) :=
  0 < q.1.2 ∧ 0 < s.P b q.1 q.2.1 q.2.2 ∧
  (b.δ*s.loc b q.1.2 q.2.1 < 3/2 ∨
    s.P b q.1 q.2.1 q.2.2-b.δ*s.Q b q.1 q.2.1 q.2.2 < 0) ∧
  |s.coeff b q.1 q.2.1 q.2.2| < C

def region (C : ℝ) := interior {q | s.accepts b C q}
abbrev Run (C : ℝ) (k : Param) (y : ℝ → ℝ) :=
  Graph (s.rhs b) (s.region b C) k (vertical k.2) y

lemma v_sq : s.v b^2 = b.δ^2 := by cases s <;> simp [v]
lemma face_mem : s.face ∈ inner := by cases s;exact left_inner;exact right_inner
lemma face_sq : s.face^2 = rad^2 := by cases s <;> simp [face]
lemma v_ne : s.v b ≠ 0 := by cases s; exact neg_ne_zero.mpr b.δpos.ne';exact b.δpos.ne'
lemma z_v : zΓ (s.v b) = zΓ b.δ := by cases s;exact zΓ_neg _;rfl

lemma loc_zero (z : ℝ) : s.loc b z 0 = s.v b/z := by simp [loc]
lemma loc_one (z : ℝ) : s.loc b z 1 = X s.face := by simp [loc,len]

lemma loc_d (z t : ℝ) : HasDerivAt (s.loc b z) (s.len b z) t :=
  (((hasDerivAt_id' t).const_mul (s.len b z)).const_add (s.v b/z)).congr_deriv (by ring)

lemma loc_cont (z : ℝ) : Continuous (s.loc b z) :=
  continuous_iff_continuousAt.mpr (fun _ => (s.loc_d b _ _).continuousAt)

lemma Y_d (x : ℝ) : HasDerivAt Y x x :=
  ((((hasDerivAt_id' x).pow 2).sub_const 1).div_const 2).congr_deriv (by norm_num)

lemma center_P (x : ℝ) : ((field center).eval (x,Y x)).1 = (x+1)^2/2 := by
  rw [field_center,canonical_eval]
  dsimp [Y];ring

lemma center_Q (x : ℝ) : ((field center).eval (x,Y x)).2 = x*((field center).eval (x,Y x)).1 := by
  rw [field_center,canonical_eval]
  dsimp [Y];ring

lemma high : 3/2 < b.δ*(b.δ/zΓ b.δ) := by
  rw [← mul_div_assoc,lt_div_iff₀ (zΓ_pos b.δpos.ne')]
  nlinarith [zΓ_eq b.δ,zΓ_pos b.δpos.ne']

lemma far : 2 < b.δ/zΓ b.δ := by
  by_contra! hn
  linarith only [high b,mul_le_mul_of_nonneg_left hn b.δpos.le,b.small]

lemma left_len : 0 < left.len b (zΓ b.δ) := by
  simp only [len,v,face,X,rad,neg_div]
  linarith only [far b]

lemma right_len : right.len b (zΓ b.δ) < 0 := by
  simp only [len,v,face,X,rad]
  linarith only [far b]

lemma loc_ne {t : ℝ} (ht : t ∈ T) : s.loc b (zΓ b.δ) t + 1 ≠ 0 := by
  have he : s.loc b (zΓ b.δ) t + 1 = s.face-s.len b (zΓ b.δ)*(1-t) := by
    unfold loc len X;ring
  rw [he]
  cases s with
  | left =>
    exact (sub_neg.mpr ((neg_lt_zero.mpr rad_pos).trans_le
      (mul_nonneg (left_len b).le (sub_nonneg.mpr ht.2)))).ne
  | right =>
    exact (sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg (right_len b).le
      (sub_nonneg.mpr ht.2)).trans_lt rad_pos)).ne'

lemma base_positive (t : ℝ) (ht : t ∈ T) : 0 < s.P b (mid b) t (s.basePath b t) := by
  change 0 < ((field center).eval (s.loc b (zΓ b.δ) t,Y (s.loc b (zΓ b.δ) t))).1
  rw [center_P]
  exact half_pos (sq_pos_of_ne_zero (s.loc_ne b ht))

lemma base_vertical : s.basePath b 0 = vertical (zΓ b.δ) := by
  have h := congrArg Prod.snd (affine_zΓ (s.v_ne b))
  rw [s.z_v b] at h
  rw [basePath,loc_zero]
  exact h.symm

lemma base_sol : Sol (s.rhs b (mid b)) (vertical (zΓ b.δ)) (s.basePath b) := by
  refine ⟨s.base_vertical b,fun t ht => ?_⟩
  have hv : s.Q b (mid b) t (s.basePath b t) =
      s.loc b (zΓ b.δ) t*s.P b (mid b) t (s.basePath b t) := center_Q _
  refine ((Y_d _).comp t (s.loc_d b (zΓ b.δ) t)).hasDerivWithinAt.congr_deriv ?_
  rw [rhs,hv,eq_div_iff (s.base_positive b t ht).ne']
  change _ = s.len b (zΓ b.δ)*_
  ring

end Side

namespace Side
variable {s : Side} {b : Block} {C : ℝ} {q : Space}

lemma smooth_x (hz : 0 < q.1.2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p : Space => s.loc b p.1.2 p.2.1) q := by
  unfold loc len
  fun_prop (disch := exact hz.ne')

lemma smooth_len (hz : 0 < q.1.2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p : Space => s.len b p.1.2) q := by
  unfold len
  fun_prop (disch := exact hz.ne')

lemma smooth_P (hz : 0 < q.1.2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (combined (s.P b)) q := by
  have hx := smooth_x (s:=s) (b:=b) hz
  unfold combined P
  simp only [field_eval]
  fun_prop

lemma smooth_Q (hz : 0 < q.1.2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (combined (s.Q b)) q := by
  have hx := smooth_x (s:=s) (b:=b) hz
  unfold combined Q
  simp only [field_eval]
  fun_prop

lemma cd_coeff (hz : 0 < q.1.2) (hp : 0 < s.P b q.1 q.2.1 q.2.2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (combined (s.coeff b)) q :=
  (((contDiffAt_const (c:=(2:ℝ))).mul (smooth_x hz)).mul (smooth_len hz)).div
    (smooth_P hz) hp.ne'

lemma region_mem (h : s.accepts b C q) : q ∈ s.region b C := by
  obtain ⟨hz,hp,ha,hc⟩ := h
  have H := (smooth_P (s:=s) (b:=b) hz).continuousAt
  have G := (smooth_Q (s:=s) (b:=b) hz).continuousAt
  have hd : ∀ᶠ p : Space in 𝓝 q,
      b.δ*s.loc b p.1.2 p.2.1 < 3/2 ∨ s.P b p.1 p.2.1 p.2.2-b.δ*s.Q b p.1 p.2.1 p.2.2 < 0 := by
    rcases ha with hl|hr
    · exact ((continuousAt_const.mul (smooth_x (s:=s) (b:=b) hz).continuousAt).tendsto.eventually_lt_const
        hl).mono fun _ h => Or.inl h
    · exact ((H.sub (continuousAt_const.mul G)).tendsto.eventually_lt_const hr).mono fun _ h => Or.inr h
  rw [region,mem_interior_iff_mem_nhds]
  filter_upwards [(show ContinuousAt (fun p : Space => p.1.2) q by fun_prop).tendsto.eventually_const_lt hz,
    H.tendsto.eventually_const_lt hp,hd,
    (cd_coeff hz hp).continuousAt.abs.tendsto.eventually_lt_const hc] with p h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

lemma smooth (s : Side) (b : Block) (C : ℝ) : Smooth (s.rhs b) (s.region b C) := by
  refine ⟨isOpen_interior,fun q hq => ?_⟩
  have h : s.accepts b C q := interior_subset hq
  exact (((smooth_len (s:=s) (b:=b) h.1).mul (smooth_Q h.1)).div (smooth_P h.1)
    h.2.1.ne').contDiffWithinAt

lemma base_run (s : Side) (b : Block) : ∃ C, s.Run b C (mid b) (s.basePath b) := by
  let u := s.basePath b
  have hc : ContinuousOn (fun t => s.coeff b (mid b) t (u t)) T := by
    intro t ht
    have hi : ContinuousWithinAt (fun v => (mid b,v,u v)) T t :=
      continuousWithinAt_const.prodMk (continuousWithinAt_id.prodMk ((s.base_sol b).cont _ ht))
    exact (cd_coeff (q:=(mid b,t,u t)) (zΓ_pos b.δpos.ne') (s.base_positive b t ht)).continuousAt.comp_continuousWithinAt
      (f:=fun v => (mid b,v,u v)) hi
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hc.abs
  refine ⟨M+1,s.base_sol b,s.smooth b _,fun t ht => region_mem ?_⟩
  have hp := s.base_positive b t ht
  refine ⟨zΓ_pos b.δpos.ne',hp,?_,lt_of_le_of_lt
    (hM (mem_image_of_mem _ ht)) (lt_add_one M)⟩
  let x := s.loc b (zΓ b.δ) t
  change b.δ*x < 3/2 ∨ s.P b (mid b) t (u t)-b.δ*s.Q b (mid b) t (u t) < 0
  have he : s.Q b (mid b) t (u t) = x*s.P b (mid b) t (u t) := center_Q _
  rw [he]
  rcases lt_or_ge (b.δ*x) (3/2) with h|h
  · exact Or.inl h
  right
  change 0 < s.P b (mid b) t (u t) at hp
  linarith only [mul_le_mul_of_nonneg_right h hp.le,hp]

end Side

end I41.Finite
