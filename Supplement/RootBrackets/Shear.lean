import Supplement.RootBrackets.Neighbor

/-!
# Recovering the two elementary shears

The rank-one identity fixes the constants at parameter one.
Independent scaling gives the long-root formula in both
orientations. For the short-root formula we specialize the
weight of D to the split case.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open Multiplicative

variable [Algebra F K] {L : Edge F K} {C : Coroots L G}
variable {P : Coordinates K F G} {i : Bool}
namespace Apartment
variable (S : Apartment P)
include S
variable [Finite G]
variable [Finite F] [Finite K]

theorem b_one (h : ∀ x y, Commute (P.B x) (P.Z y)) (y : F) :
    ⁅P.B 1,P.E y⁆ = P.Z y := by
  obtain ⟨_,C,i,R,o⟩ := S.placed
  have m := R.coefficient i ((CommuteSubgroups.ranges o.b o.third).mpr h) (at_root (o.e R) y)
  rw [o.oneB,←o.long] at m
  exact m

theorem a_one (h : ∀ x y, Commute (P.A x) (P.D y)) (y : K) :
    ⁅P.A 1,P.C y⁆ = P.D y := by
  obtain ⟨_,C,i,R,o⟩ := S.placed
  have u : Set.range P.C = ↑(C.root (!i) 4) := by rw [o.second,R.reverse i (by decide : 1 < 6)]
  have v : Set.range P.A = ↑(C.root (!i) 0) := o.baseA
  have m := R.coefficient (!i) ((CommuteSubgroups.ranges v o.fourth).mpr h) (at_root u y)
  rw [o.oneA,←o.short] at m
  exact m

theorem BE (h : ∀ x y, Commute (P.B x) (P.Z y)) (x y : F) :
    ⁅P.B x,P.E y⁆ = P.Z (x*y) := by
  by_cases n : x = 0
  · simp [n,Coordinates.B,commutatorElement_def]
  let u := Units.mk0 x n
  obtain ⟨g,w⟩ := S.action 1 u
  have m := congrArg (MulAut.conj g) (S.b_one h (↑u⁻¹*y))
  rw [map_commutatorElement,w.b,w.e,w.z,map_one,one_mul,one_mul,mul_one,←mul_assoc,
    ←Units.val_mul,mul_inv_cancel,Units.val_one,one_mul,←mul_assoc,←Units.val_mul,
    sq,mul_inv_cancel_right] at m
  exact m

end Apartment

namespace Apartment
variable {P : Coordinates F F G} (S : Apartment P) [Finite F] [Finite G]
include S

theorem AC (cube : ∀ a, P.down a = a^3) (h : ∀ x y, Commute (P.A x) (P.D y)) (x y : F) :
    ⁅P.A x,P.C y⁆ = P.D (x*y) := by
  by_cases n : x = 0
  · simp [n,Coordinates.A,commutatorElement_def]
  let u := Units.mk0 x n
  obtain ⟨g,w⟩ := S.action u 1
  have m := congrArg (MulAut.conj g) (S.a_one h (↑u⁻¹*y))
  have l : P.lift (u^3) = u^3 := Units.ext (S.included _)
  rw [map_commutatorElement,w.a,w.c,w.d,map_one,mul_one,mul_one,mul_one,cube,l,pow_succ,
    mul_div_cancel_right,←mul_assoc,←Units.val_mul,mul_inv_cancel,Units.val_one,one_mul,
    ←mul_assoc,←Units.val_mul,sq,mul_inv_cancel_right] at m
  exact m

end Apartment

end QIso.Supplement.Hexagon
