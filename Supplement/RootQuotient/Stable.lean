import Supplement.RootQuotient.Segment
import Supplement.RootBrackets.Vanish

/-!
# Stability of the omitted terms

If A centralizes D then it preserves the three inner terms
D, Z, C. For E we will use the case where E centralizes Z.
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
namespace Orientation
variable (o : Orientation P C i) (R : Relations C) [Finite G]
include o R
open Apartment
variable [Finite F] [Finite K] (S : Apartment P)
include S

theorem preserve_A (h : ∀ x y, Commute (P.A x) (P.D y)) (a : K)
    {x : G} (m : x ∈ C.segment (!i) 2 5) :
    MulAut.conj (P.A a) x ∈ C.segment (!i) 2 5 := by
  apply o.preserve R _ _ _ _ m
  · intro t
    rw [MulAut.conj_apply,(h _ _).mul_inv_cancel]
    exact o.mem_D t
  · intro t
    rw [MulAut.conj_apply,(S.AZ _ _).mul_inv_cancel]
    exact o.mem_Z R t
  intro t
  have b := R.middle (!i) ((CommuteSubgroups.ranges o.a0 o.fourth).mpr h)
  have v := commutator_le.mp b _ (at_root o.a0 a) _ (at_root (o.c4 R) t)
  have u := (C.segment (!i) 2 5).mul_mem (C.member (by decide : 2 ≤ 2) (by decide) v) (o.mem_C R t)
  rw [commutatorElement_def,inv_mul_cancel_right] at u
  exact u

theorem preserve_E (h : ∀ x y, Commute (P.E x) (P.Z y)) (a : F)
    {x : G} (m : x ∈ C.segment (!i) 2 5) :
    MulAut.conj (P.E a) x ∈ C.segment (!i) 2 5 := by
  apply o.preserve R _ _ _ _ m
  · intro t
    rw [MulAut.conj_apply,(S.DE _ _).symm.mul_inv_cancel]
    exact o.mem_D t
  · intro t
    rw [MulAut.conj_apply,(h _ _).mul_inv_cancel]
    exact o.mem_Z R t
  intro t
  rw [MulAut.conj_apply,(S.CE _ _).symm.mul_inv_cancel]
  exact o.mem_C R t

end Orientation

end QIso.Supplement.Hexagon
