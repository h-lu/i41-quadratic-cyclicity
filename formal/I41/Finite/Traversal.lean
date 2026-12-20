module

public import I41.Finite.Focus
public import I41.Circuit.Physical

@[expose] public section

/-! Physical trajectories joining two points with no intermediate
hit of the chosen ray on the right line. -/
noncomputable section
open Set hiding center
open Filter Topology Real Function
namespace I41.Finite
open Circuit I41.Count Lower

def ray (b : Block) := {q : Plane | 3/2 < b.δ*q.1 ∧ q.1 = b.δ*q.2}
def Traverse (F : QuadField) (Q : Set Plane) (a b : Plane) :=
  ∃ S, Ride F univ Q (fun _ => 0) a b S 0

variable {F : QuadField} {Q : Set Plane} {a c d : Plane}
    {γ : ℝ → Plane} {τ : ℝ → ℝ} {b : Block} {θ : Params} {h t x z : ℝ}

lemma Traverse.trans (p : Traverse F Q a c) (q : Traverse F Q c d) (hc : c ∉ Q) :
    Traverse F Q a d := by
  obtain ⟨S,hS⟩ := p
  obtain ⟨R,hR⟩ := q
  exact ⟨S ∪ R,by simpa only [add_zero] using hS.join hR continuousOn_const hc⟩

lemma Traverse.positive (hs : ContinuousOn τ T)
    (hp : ∀ t ∈ T, 0 < τ t)
    (hγ : ∀ t ∈ T, HasDerivWithinAt γ (τ t • F.eval (γ t)) T t)
    (hq : ∀ t ∈ Ioo (0:ℝ) 1, γ t ∉ Q) : Traverse F Q (γ 0) (γ 1) := by
  have hr := ride_of_param (cost:=fun _ => 0) (D:=univ) (F:=F) continuousOn_const hs hp
    (fun _ _ => mem_univ _) hγ hq
  exact ⟨γ '' T,by simpa only [mul_zero,intervalIntegral.integral_zero] using hr⟩

lemma Traverse.negative (hs : ContinuousOn τ T)
    (hp : ∀ t ∈ T, τ t < 0)
    (hγ : ∀ t ∈ T, HasDerivWithinAt γ (τ t • F.eval (γ t)) T t)
    (hq : ∀ t ∈ Ioo (0:ℝ) 1, γ t ∉ Q) : Traverse F Q (γ 1) (γ 0) := by
  have hr := ride_of_negative (cost:=fun _ => 0) (D:=univ) (F:=F) continuousOn_const hs hp
    (fun _ _ => mem_univ _) hγ hq
  exact ⟨γ '' T,by simpa only [mul_zero,intervalIntegral.integral_zero,neg_zero] using hr⟩

lemma traverse_infinity (p : Through b θ h) (g : Good b θ) :
    Traverse (field θ) (ray b) (affine b.δ h) (affine (-b.δ) (exitHeight b θ h)) := by
  obtain ⟨d,hd,u,hu,hv,hS,_,hdu,hq,hi⟩ := p.physical g
  exact ⟨_,d,hd,u,hu,hv,hS,subset_univ _,hdu,fun t ht hm => hq _ ht (Or.inl hm.2),hi⟩

lemma away {p : Plane} (hp : p.1 ≤ 0) (b : Block) : p ∉ ray b := by
  intro h
  linarith only [h.1,mul_nonpos_of_nonneg_of_nonpos b.δpos.le hp]

lemma point_away (θ : Params) (b : Block) (hx : x ∈ inner) (z : ℝ) : point θ x z ∉ ray b :=
  away (by change x-1 ≤ 0; linarith [hx.2,show rad = 1/100 by rfl]) _

lemma affine_away (b : Block) (hh : 0 < h) : affine (-b.δ) h ∉ ray b :=
  away (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr b.δpos.le) hh.le) _

def route (θ : Params) (h t : ℝ) := point θ (axis t) ((neck θ).path t h)
def clock (θ : Params) (h t : ℝ) :=
  2*rad/(speed θ (axis t) ((neck θ).path t h)*(neck θ).path t h)

lemma Safe.route_eq (p : Safe θ x z) (hz : 0 < z) :
    (2*rad,n₁ θ x*(2*rad)-2*rad*(force θ x/z+drift θ x z)) =
      (2*rad/(speed θ x z*z)) • (field θ).eval (point θ x z) := by
  have hs := p.regular
  have h := p.second
  rw [p.first] at h
  apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · rw [p.first,div_mul_cancel₀ _ (mul_pos hs hz).ne']
  · field_simp
    linear_combination rad*h

lemma core_traverse (s : Stable θ) (p : (neck θ).Passage h) (b : Block) :
    Traverse (field θ) (ray b) (point θ (-rad) h) (point θ rad ((neck θ).exit h)) := by
  let y (t : ℝ) := (neck θ).path t h
  have hp (t : ℝ) (ht : t ∈ T) : Safe θ (axis t) (y t) :=
    s.safe (axis_mem ht) (small_inner (p.value ht))
  have hs : ContinuousOn (clock θ h) T := by
    have hc : ContinuousOn (fun t => speed θ (axis t) (y t)) T := by
      intro t ht
      have hj : ContinuousWithinAt (fun u => ((θ,axis u),y u)) T t :=
        (continuousWithinAt_const.prodMk (axis_deriv t).continuousAt.continuousWithinAt).prodMk
          (p.path_cont t ht)
      exact (hp t ht).V_cd.continuousAt.comp_continuousWithinAt
        (f:=fun u => ((θ,axis u),y u)) hj
    exact continuousOn_const.div (hc.mul p.path_cont)
      (fun t ht => (mul_pos (hp t ht).regular (p.value ht).1).ne')
  have hd (t : ℝ) (ht : t ∈ T) : HasDerivWithinAt (route θ h)
      (clock θ h t • (field θ).eval (route θ h t)) T t := by
    have hx := axis_deriv t
    have hz : HasDerivWithinAt y ((neck θ).rhs t (y t)) T t := p.graph.ode t ht
    have hn := (hp t ht).derivative.comp t hx
    exact (((hx.sub_const 1).hasDerivWithinAt).prodMk (hn.hasDerivWithinAt.sub hz)).congr_deriv
      ((hp t ht).route_eq (p.value ht).1)
  have HA := Traverse.positive (F:=field θ) (γ:=route θ h) hs
    (fun t ht => div_pos (mul_pos two_pos rad_pos) (mul_pos (hp t ht).regular (p.value ht).1))
    hd (fun t ht => point_away θ b (axis_mem (Ioo_subset_Icc_self ht)) _)
  simpa only [route,axis_zero,axis_one,p.init,Neck.exit] using HA

end I41.Finite
