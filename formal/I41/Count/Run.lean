module

public import I41.Count.Variation

@[expose] public section

/-! The scalar variables needed in the estimates, restricted to one
chosen input. The realization lemma at the end supplies all equations
from the differentiated actual flow. -/
noncomputable section
open Set Filter Topology Real Function
namespace I41.Count

structure Run where
  s : Arm
  z : ℝ → ℝ
  J : ℝ → ℝ
  U : ℝ → ℝ
  B : ℝ → ℝ

namespace Run
variable (u : Run)

def D := u.s.den u.z
def V (t : ℝ) := u.D t*u.J t
def F (t : ℝ) := 1-u.J t
def M (t : ℝ) := log (u.J t)+log (u.D t)-u.s.b*log (u.z t)
def K (t : ℝ) := u.U t+u.s.b-u.J t*(1+u.s.b-u.z t/u.D t)
def J₁ (t : ℝ) := u.J t*(u.K t+u.J t)
def K₁ (t : ℝ) := u.B t-u.J₁ t*(1+u.s.b-u.z t/u.D t)-u.z t*(u.J t)^2*u.s.A t/(u.D t)^2
def mass (t : ℝ) := u.s.f t*u.z t*u.J t/(u.D t)^2
def drift (t : ℝ) := u.s.j t*u.z t*u.J t/(u.D t)^2
def rate (t : ℝ) := u.K t+2*u.z t*u.J t/u.D t
def gap (t : ℝ) := u.U t-u.s.l t*u.F t
def error (t : ℝ) := u.B t+u.s.l t*u.J₁ t-u.s.H t*u.V t*u.F t

structure Valid : Prop where
  flight : u.s.Flight u.z
  Jpos : ∀ t ∈ u.s.I, 0 < u.J t
  Jcont : ContinuousOn u.J u.s.I
  Ucont : ContinuousOn u.U u.s.I
  Bcont : ContinuousOn u.B u.s.I
  J' : ∀ t ∈ interior u.s.I, HasDerivAt u.J (-u.mass t) t
  M' : ∀ t ∈ interior u.s.I, HasDerivAt u.M ((1-u.s.b)*u.s.k t+u.s.j t/u.D t) t
  U' : ∀ t ∈ interior u.s.I, HasDerivAt u.U (u.drift t) t
  B' : ∀ t ∈ interior u.s.I, HasDerivAt u.B (u.drift t*u.rate t) t
  J₁' : ∀ t ∈ interior u.s.I, HasDerivAt u.J₁ (-u.mass t*u.rate t) t

variable {u : Run} {t : ℝ}
namespace Valid
lemma ok (p : u.Valid) : u.s.Ok := p.flight.ok
lemma zero (p : u.Valid) : 0 ∈ u.s.I := p.ok.zero
lemma last (p : u.Valid) : u.s.T ∈ u.s.I := p.ok.last
lemma zcont (p : u.Valid) : ContinuousOn u.z u.s.I := p.flight.z_cont
lemma zpos (p : u.Valid) (ht : t ∈ u.s.I) : 0 < u.z t := p.flight.z_pos _ ht
lemma Dcont (p : u.Valid) : ContinuousOn u.D u.s.I := p.flight.D_cont
lemma Dpos (p : u.Valid) (ht : t ∈ u.s.I) : 0 < u.D t := p.flight.positive _ ht
lemma D' (p : u.Valid) (ht : t ∈ interior u.s.I) : HasDerivAt u.D
    (u.s.k t*u.D t+u.s.f t*(u.z t/u.D t+u.s.b)+u.s.j t) t := p.flight.D_deriv ht
lemma z' (p : u.Valid) (ht : t ∈ interior u.s.I) :
    HasDerivAt u.z (u.s.k t*u.z t+u.s.f t*u.z t/u.D t) t := p.flight.ode _ ht
lemma Vpos (p : u.Valid) (ht : t ∈ u.s.I) : 0 < u.V t := mul_pos (p.Dpos ht) (p.Jpos _ ht)
lemma Vcont (p : u.Valid) : ContinuousOn u.V u.s.I := p.Dcont.mul p.Jcont
lemma Mcont (p : u.Valid) : ContinuousOn u.M u.s.I :=
  ((p.Jcont.log (fun _ ht => (p.Jpos _ ht).ne')).add
    (p.Dcont.log (fun _ ht => (p.Dpos ht).ne'))).sub
    (continuousOn_const.mul (p.zcont.log fun _ ht => (p.zpos ht).ne'))
lemma Kcont (p : u.Valid) : ContinuousOn u.K u.s.I :=
  (p.Ucont.add continuousOn_const).sub
    (p.Jcont.mul (continuousOn_const.sub (p.zcont.div p.Dcont fun _ ht => (p.Dpos ht).ne')))
lemma J₁cont (p : u.Valid) : ContinuousOn u.J₁ u.s.I := p.Jcont.mul (p.Kcont.add p.Jcont)
lemma mass_nonneg (p : u.Valid) (ht : t ∈ u.s.I) : 0 ≤ u.mass t :=
  div_nonneg (mul_nonneg (mul_nonneg (p.ok.f_nonneg ht) (p.zpos ht).le) (p.Jpos _ ht).le)
    (sq_nonneg _)
lemma J_anti (p : u.Valid) : AntitoneOn u.J u.s.I := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) p.Jcont
    (fun t ht => (p.J' t ht).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  rw [(p.J' _ ht).deriv]
  exact neg_nonpos.mpr (p.mass_nonneg (interior_subset ht))
lemma D_zero (p : u.Valid) : u.D 0 = u.z 0+u.s.a := by rw [D,Arm.den,p.ok.start]
lemma drift_eq (_p : u.Valid) (ht : t ∈ interior u.s.I) : u.drift t = u.s.l t*u.mass t := by
  rw [Arm.I,interior_Icc] at ht
  rw [drift,u.s.j_eq ht.1.ne',mass]
  ring
lemma V' (p : u.Valid) (ht : t ∈ interior u.s.I) :
    HasDerivAt u.V ((u.s.k t+(u.s.f t*u.s.b+u.s.j t)/u.D t)*u.V t) t := by
  apply ((p.D' ht).mul (p.J' _ ht)).congr_deriv
  have hd := p.Dpos (interior_subset ht)
  unfold mass V
  field_simp
  ring
end Valid
end Run

def record (s : Arm) (Z : Family) (r : ℝ → ℝ) (h : ℝ) : Run :=
  ⟨s,profile Z h,profile (J r Z) h,profile (U s Z r) h,profile (B₁ s Z r) h⟩

variable {s : Arm} {Z : Family} {r : ℝ → ℝ} {h t : ℝ}

lemma Deform.record_J₁ (p : Deform s Z r h) (ht : t ∈ s.I) :
    (record s Z r h).J₁ t = J₁ r Z t h := (p.K_eq ht).symm

lemma Deform.record_K₁ (p : Deform s Z r h) (ht : t ∈ s.I) :
    (record s Z r h).K₁ t = K₁ s Z r t h := by
  rw [Run.K₁,p.record_J₁ ht]; rfl

theorem Deform.valid (p : Deform s Z r h) : (record s Z r h).Valid := by
  refine ⟨p.slice.flight,fun _ ht => p.J_pos ht,fun _ ht => (p.J_joint ht).cont ht,
    fun _ ht => (p.U_joint ht).cont ht,fun _ ht => (p.B_joint ht).cont ht,
    fun _ ht => p.J_t ht,fun _ ht => p.moment_t ht,fun _ ht => p.U_t ht,
    fun _ ht => p.B_t ht,?_⟩
  intro x hx
  apply (p.J₁_t hx).congr_of_eventuallyEq
  exact (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hx)).mono
    fun _ ht => p.record_J₁ ht

end I41.Count
