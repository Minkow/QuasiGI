import Supplement.MinusSix.Anisotropic

/-!
# Lengths in hyperbolic coordinates

In a hyperbolic plane and its perpendicular complement the
quadratic form is the product of the two plane coordinates plus
the residual form.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.MinusSix
open Module Submodule Isometry PolarPair Recognition
open Polar hiding step
open FullDegree
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O} {x y w z u v' : V} {t d c a b : K}
  {H : Subgroup (V ≃ₗ[K] V)} {g h f j : V ≃ₗ[K] V}

theorem split (r : Ordinary O) (P : Pair O) (a b : K) (x : P.part.rest) :
    Q O (P.part.split ((a,b),x)) = a*b + Q P.residual x := by
  have k := (P.part.orth _).mp x.property (a,b)
  rw [P.part.apply,r.double,k,add_zero]
  change Q O (a • P.u + b • P.v) + Q O x.val = _
  rw [r.double,r.scale,r.scale,singular (singular_u P),
    singular (show Singular O P.v from ⟨P.vv,P.qv⟩),r.left_scale,O.B.scale,P.uv,r.sign,
    mul_zero,mul_zero,zero_add,zero_add,mul_one]
  rfl

theorem gap (r : Ordinary O) (P : Pair O) (a b c d : K) (x y : P.part.rest) :
    Q O (P.part.split ((a,b),x) - P.part.split ((c,d),y)) =
      (a-c)*(b-d) + Q P.residual (x-y) := by
  rw [←map_sub]
  exact split r P (a-c) (b-d) (x-y)

theorem opposite (r : Ordinary O) (x y : V) : Q O (y-x) = Q O (x-y) := by
  rw [r.sub,r.sub,r.swap x y,add_comm]

theorem self (r : Ordinary O) (x : V) : Q O (x-x) = 0 := by
  rw [r.sub,r.mark,two_mul,sub_self]

theorem triangle (r : Ordinary O) (s : Small K) (p : Q O y = -Q O x)
    (k : O.B x y = -Q O x) : ∃ z,
      Q O z = -Q O x ∧ Q O (x-y) = Q O x ∧ Q O (x-z) = Q O x ∧ Q O (y-z) = Q O x := by
  let z := (-1 : K) • (x+y)
  have h : Q O z = -Q O x := by
    unfold z
    rw [r.scale,r.double,p,k]
    ring
  have b : O.B x z = -Q O x := by
    unfold z
    rw [O.B.scale,O.B.add,r.mark,k]
    ring
  have d : O.B y z = 3 * Q O x := by
    unfold z
    rw [O.B.scale,O.B.add,r.swap x y,k,r.mark,p]
    ring
  refine ⟨z,h,?_,?_,?_⟩
  · rw [r.sub,p,k]
    ring
  · rw [r.sub,h,b]
    ring
  rw [r.sub,p,h,d]
  linear_combination -Q O x * s.six

end QIso.Supplement.MinusSix
