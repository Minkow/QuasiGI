import Supplement.AffinePolar.Directions

/-!
# The missing coordinate in the open chart

For a nonzero projection, pair against a singular direction with
a prescribed value. For the zero projection, translate by a nonzero
singular vector first. This also recovers scalars when the point
line has more than two singular points.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.AffinePolar
open Module Submodule Recognition Isometry
open Polar hiding step
universe v u
variable {K V W : Type v} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {O : Model K V} {D : Model K W} {x y z : V} {a b c : K}

variable {e : PolarPoint O ≃ PolarPoint D} {P : Pair O} {Q : Pair D}
  {v z : P.part.rest} {w t : Q.part.rest}

variable {A : P.part.rest ≃+ Q.part.rest} {τ : K ≃+* K}

structure Calibrated (e : PolarPoint O ≃ PolarPoint D) (P : Pair O) (Q : Pair D)
    (A : P.part.rest ≃+ Q.part.rest) (τ : K ≃+* K) (c : K) : Prop where
  based : Based e P Q
  map : ∀ z, Graph e P Q z (A z)
  low : 3 ≤ finrank K P.part.rest
  high : 3 ≤ finrank K Q.part.rest
  scale : ∀ a : K, ∀ z, A (a • z) = τ a • A z
  nz : c ≠ 0
  pair : ∀ z v, Q.residual.B (A z) (A v) = c * τ (P.residual.B z v)

theorem prescribe [Finite V] [Finite K] (d : 3 ≤ finrank K V) (k : x ≠ 0) (a : K) :
    ∃ z, Singular O z ∧ O.B z x = a := by
  have b : ∃ y, Singular O y ∧ O.B y x ≠ 0 := by
    by_contra! t
    apply k
    apply O.B.reg
    intro v
    obtain ⟨u,v,w,p,q,r,h⟩ := spans O d v
    rw [h,O.B.sub_right,O.B.add,O.B.flip_zero (t _ p),O.B.flip_zero (t _ q),
      O.B.flip_zero (t _ r),zero_add,sub_zero]
  obtain ⟨y,s,n⟩ := b
  exact ⟨_,s.scale (O.B.σ.symm (a/O.B y x)),
    by rw [O.B.scale_left,O.B.σ.apply_symm_apply,div_mul_cancel₀ _ n]⟩

theorem parallel (v z : P.part.rest) (a : K) :
    O.B (chart P v.val 0) (chart P z.val a) = P.residual.B v z + a := by
  have y := O.B.flip_zero (chart_coeff P (right_zero P v) 0)
  rw [show chart P z.val a = edge P z a + P.v by rw [edge,chart]; abel,
    O.B.add,y,add_zero,incidence]

variable [Finite K] [Finite V] [Finite W] (l : Calibrated e P Q A τ c)

include l

theorem Calibrated.nonzero (p : Singular O (chart P z.val a)) (n : z ≠ 0) :
    Link e (chart P z.val a) (chart Q (A z).val (c * τ a)) := by
  obtain ⟨v,s,t⟩ := prescribe (O := P.residual) l.low n (-a)
  obtain ⟨w,b,m⟩ := l.based.chart p
  have k := Graph.unique (show Graph e P Q z w from ⟨a,b,m⟩) (l.map z) l.based l.high
  subst w
  have u := (chart_zero l.based l.high l.map s).orth m l.based.col
  rw [parallel,parallel,l.pair,t,map_neg,mul_neg,neg_add_cancel] at u
  have t : b = c * τ a := by simpa using eq_neg_of_add_eq_zero_right (u.mp rfl)
  rwa [t] at m

theorem Calibrated.open_chart (p : Singular O (chart P z.val a)) :
    Link e (chart P z.val a) (chart Q (A z).val (c * τ a)) := by
  by_cases n : z = 0
  case neg => exact l.nonzero p n
  subst z
  obtain ⟨R⟩ := PolarIndex.pair P.residual l.low
  have nz := (pair_nz R).1
  have s : Singular P.residual R.u := ⟨R.uu,R.qu⟩
  have t : O.B R.u.val (chart P (0:P.part.rest).val a) = 0 := by
    rw [chart,Submodule.coe_zero,zero_add,O.B.add,O.B.scale,left_zero,right_zero,mul_zero,add_zero]
  have b := (show Singular O R.u.val from s).add p t
  rw [chart,Submodule.coe_zero,zero_add] at b
  have k := l.nonzero (z := R.u) (a := a) b nz
  have u := direction l.based l.high l.map s nz
  obtain ⟨w,d,m⟩ := l.based.chart p
  have j := Graph.unique (show Graph e P Q 0 w from ⟨a,d,m⟩) (l.map 0) l.based l.high
  subst w
  have o := k.orth m l.based.col
  have r : O.B (chart P R.u.val a) (chart P (0:P.part.rest).val a) = 0 := by
    change O.B (R.u.val + (P.v+a • P.u)) _ = 0
    rw [O.B.add_left,t,zero_add]
    simpa only [chart,Submodule.coe_zero,zero_add] using p.1
  have f := o.mp r
  let y := chart Q (A R.u).val (c * τ a)
  have i : D.B y (A R.u).val = 0 := by
    unfold y
    rw [chart,D.B.add_left,D.B.add_left,D.B.scale_left,FullDegree.left,FullDegree.right,
      mul_zero,add_zero,add_zero]
    exact u.target.1
  have eq : chart Q (A 0).val d = y + (d-c * τ a) • Q.u - (A R.u).val := by
    unfold y
    rw [map_zero,Submodule.coe_zero,chart,chart,sub_smul]
    abel
  change D.B y _ = 0 at f
  have sy : D.B y y = 0 := k.target.1
  have hy : D.B y Q.u = 1 := chart_unit Q (left_zero Q _) _
  rw [eq,D.B.sub_right,i,sub_zero,D.B.add,sy,zero_add,D.B.scale,hy,mul_one,sub_eq_zero] at f
  rwa [f] at m

theorem Calibrated.at_edge (p : Singular P.residual z) (n : edge P z a ≠ 0) :
    Link e (edge P z a) (edge Q (A z) (c * τ a)) := by
  by_cases k : z = 0
  · subst z
    have d : a ≠ 0 := by intro h; exact n (by rw [edge,h,Submodule.coe_zero,zero_smul,add_zero])
    rw [edge,edge,map_zero,Submodule.coe_zero,Submodule.coe_zero,zero_add,zero_add]
    exact (l.based.fst.left d).right (mul_ne_zero l.nz ((map_ne_zero _).mpr d))
  obtain ⟨b,m⟩ := l.based.boundary (direction l.based l.high l.map p k) a
  obtain ⟨v,_,r⟩ := prescribe (O := P.residual) l.low k (-a)
  obtain ⟨i,j,t⟩ := l.map v
  have u := t.orth m l.based.col
  rw [incidence,incidence,l.pair,r,map_neg,mul_neg,neg_add_cancel] at u
  have e : b = c * τ a := by simpa using eq_neg_of_add_eq_zero_right (u.mp rfl)
  rwa [e] at m

end QIso.Supplement.AffinePolar
