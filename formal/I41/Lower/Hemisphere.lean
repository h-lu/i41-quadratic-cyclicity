module

public import I41.Lower.Coordinates
public import I41.Lower.Line
public import I41.Lower.OuterEquation

@[expose] public section

/-! A common continuous parametrization of the parabolic graphic and
its nearby affine translates on the round upper hemisphere. -/
noncomputable section
open Set Filter Topology Real Function Metric
namespace I41.Lower
open Line

def ray (c v z : ℝ) : Vec3 :=
  vec3 (2*lam*v) (4/3*(1-(c+1)/2*z)-2/3*v) |z|

lemma ray_ne (c v z : ℝ) : ray c v z ≠ 0 := by
  intro he
  have hz : |z| = 0 := by simpa [ray] using congrArg (fun u : Vec3 => u 2) he
  have hv : 2*lam*v = 0 := by simpa [ray] using congrArg (fun u : Vec3 => u 0) he
  have hv' := (mul_eq_zero.mp hv).resolve_left (mul_pos (by norm_num) lam_pos).ne'
  have hu := congrArg (fun u : Vec3 => u 1) he
  norm_num [ray,hv',abs_eq_zero.mp hz] at hu

lemma ray_nonneg (c v z : ℝ) : 0 ≤ ray c v z 2 := abs_nonneg _

def view (c v z : ℝ) := normalizeDisc (ray c v z) (ray_ne _ _ _) (ray_nonneg _ _ _)

lemma view_zero (c : ℝ) : view c 0 0 = q := by
  apply PoincareDisc.val_injective
  have he : ray c 0 0 = vec3 0 (4/3) 0 := by simp [ray]
  change ‖ray c 0 0‖⁻¹ • ray c 0 0 = vec3 0 1 0
  rw [he,norm_vec3]
  rw [zero_pow (by norm_num : 2 ≠ 0),zero_add,add_zero,sqrt_sq (by norm_num : (0:ℝ) ≤ 4/3)]
  ext i
  fin_cases i <;> norm_num [vec3]

lemma view_affine {z : ℝ} (hz : 0 < z) (c x : ℝ) :
    view c (x*z) z = poincareEmbed (original (x,1/z-(c+1)/2)) := by
  have he : ray c (x*z) z =
      vec3 (2*lam*x/(1/z)) ((4/3*(1/z-(c+1)/2)-2/3*x)/(1/z)) (1/(1/z)) := by
    rw [ray,abs_of_pos hz]
    congr 1 <;> field_simp
  rw [view,original_apply]
  have aux : ∀ w : Vec3, ∀ hn : w ≠ 0, ∀ hp : 0 ≤ w 2,
      w = vec3 (2*lam*x/(1/z)) ((4/3*(1/z-(c+1)/2)-2/3*x)/(1/z)) (1/(1/z)) →
      normalizeDisc w hn hp = poincareEmbed (2*lam*x,4/3*(1/z-(c+1)/2)-2/3*x) := by
    rintro _ hn hp rfl
    exact normalizeDisc_poincareEmbed_pre (one_div_pos.mpr hz) _ _
  exact aux _ _ _ he

variable {α : Type*} {l : Filter α} {C₀ V Z₀ : α → ℝ} {c v z : ℝ}

lemma view_limit (hc : Tendsto C₀ l (𝓝 c)) (hv : Tendsto V l (𝓝 v))
    (hz : Tendsto Z₀ l (𝓝 z)) :
    Tendsto (fun i => view (C₀ i) (V i) (Z₀ i)) l (𝓝 (view c v z)) := by
  have hr : Continuous (fun p : ℝ × Plane => ray p.1 p.2.1 p.2.2) := by
    unfold ray
    fun_prop
  have ht := (hr.tendsto (c,v,z)).comp (hc.prodMk_nhds (hv.prodMk_nhds hz))
  have he : Tendsto (fun i => (view (C₀ i) (V i) (Z₀ i)).val) l (𝓝 (view c v z).val) :=
    (ht.norm.inv₀ (norm_ne_zero_iff.mpr (ray_ne _ _ _))).smul ht
  have hn := (tendsto_iff_norm_sub_tendsto_zero.mp he).const_mul (π/2)
  rw [mul_zero] at hn
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun _ => PoincareDisc.dist_le_pi_div_two_mul_norm_sub _ _) hn)

def atlas (c t : ℝ) := view c (2*Line.B t) (2*Line.A t)
def sample (c t : ℝ) := atlas c (mix (-1) 1 t)

lemma atlas_limit {t : ℝ} {u : α → ℝ} (hc : Tendsto C₀ l (𝓝 c)) (hu : Tendsto u l (𝓝 t)) :
    Tendsto (fun i => atlas (C₀ i) (u i)) l (𝓝 (atlas c t)) :=
  view_limit hc (((smooth_B.continuous.tendsto t).comp hu).const_mul _)
    (((smooth_A.continuous.tendsto t).comp hu).const_mul _)

lemma sample_limit {t : ℝ} {u : α → ℝ} (hc : Tendsto C₀ l (𝓝 c)) (hu : Tendsto u l (𝓝 t)) :
    Tendsto (fun i => sample (C₀ i) (u i)) l (𝓝 (sample c t)) :=
  atlas_limit hc (mix_limit tendsto_const_nhds tendsto_const_nhds hu)

lemma sample_cont (c : ℝ) : Continuous (sample c) :=
  continuous_iff_continuousAt.mpr fun _ => sample_limit tendsto_const_nhds tendsto_id

lemma atlas_affine (c : ℝ) {t : ℝ} (ht : t ∈ openI) :
    atlas c t = poincareEmbed (original (curve c (X t))) := by
  rw [atlas,B_eq ht,show 2*(X t*Line.A t) = X t*(2*Line.A t) by ring,
    view_affine (mul_pos (by norm_num) (A_pos ht))]
  have h : 1/(2*Line.A t) - (c+1)/2 = (X t^2-c)/2 := by
    rw [A_eq ht]
    field_simp
    ring
  rw [h]
  rfl

lemma atlas_end (c : ℝ) {t : ℝ} (ht : t = -1 ∨ t = 1) : atlas c t = q := by
  obtain ⟨ha,hb,_,_⟩ := edge ht
  simp [atlas,ha,hb,view_zero]

lemma sample_left (c : ℝ) : sample c 0 = q := by
  rw [sample,mix_left,atlas_end c (Or.inl rfl)]
lemma sample_right (c : ℝ) : sample c 1 = q := by
  rw [sample,mix_right,atlas_end c (Or.inr rfl)]

lemma atlas_arc {t : ℝ} (ht : t ∈ openI) : atlas 1 t = arc (2*lam*X t) := by
  rw [atlas_affine 1 ht,original_curve]
  rfl

lemma q_incoming : q ∈ incoming := by
  have h : Tendsto (atlas 1) (𝓝[>] (-1)) (𝓝 q) := by
    rw [← atlas_end 1 (Or.inl rfl)]
    exact atlas_limit tendsto_const_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  apply mem_closure_of_tendsto h
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1:ℝ) < 1),
    X_bot.eventually (eventually_lt_atBot (-1))] with t ht hx
  rw [atlas_arc ht]
  refine mem_image_of_mem _ (show 2*lam*X t < -2*lam from ?_)
  nlinarith [mul_lt_mul_of_pos_left hx lam_pos]

lemma q_outgoing : q ∈ outgoing := by
  have h : Tendsto (atlas 1) (𝓝[<] 1) (𝓝 q) := by
    rw [← atlas_end 1 (Or.inr rfl)]
    exact atlas_limit tendsto_const_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  apply mem_closure_of_tendsto h
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1:ℝ) < 1),
    X_top.eventually (eventually_gt_atTop (-1))] with t ht hx
  rw [atlas_arc ht]
  refine mem_image_of_mem _ (show -2*lam < 2*lam*X t from ?_)
  nlinarith [mul_lt_mul_of_pos_left hx lam_pos]

lemma sample_graphic : sample 1 '' T = graphic := by
  apply le_antisymm
  · rintro _ ⟨t,ht,rfl⟩
    rcases ht.1.eq_or_lt with ha|ha
    · rw [← ha,sample_left]; exact Or.inl q_incoming
    rcases ht.2.eq_or_lt with hb|hb
    · rw [hb,sample_right]; exact Or.inr q_outgoing
    rw [sample,atlas_arc (mix_open ⟨ha,hb⟩)]
    exact arc_mem _
  · rw [← original_curve_closure]
    apply closure_minimal _ (isCompact_Icc.image (sample_cont 1)).isClosed
    rintro _ ⟨x,rfl⟩
    obtain ⟨hl,hr⟩ := coord_mem x
    refine ⟨(coord x+1)/2,⟨by linarith,by linarith⟩,?_⟩
    rw [sample,show mix (-1) 1 ((coord x+1)/2) = coord x by unfold mix; ring,
      atlas_affine 1 (coord_mem x),X_coord]

lemma graphic_exact : graphic = insert q (range arc) := by
  refine le_antisymm ?_ (insert_subset (Or.inl q_incoming) (range_subset_iff.mpr arc_mem))
  rw [← sample_graphic]
  rintro _ ⟨t,ht,rfl⟩
  rcases ht.1.eq_or_lt with ha|ha
  · simp [← ha,sample_left]
  rcases ht.2.eq_or_lt with hb|hb
  · simp [hb,sample_right]
  rw [sample,atlas_arc (mix_open ⟨ha,hb⟩)]
  exact mem_insert_of_mem _ (mem_range_self _)

end I41.Lower
