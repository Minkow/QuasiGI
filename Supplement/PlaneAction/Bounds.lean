import Supplement.PlaneAction.Automorphisms
import Supplement.PlaneAction.Generate
import Supplement.Index.SmallActions
import Mathlib.GroupTheory.Nilpotent

/-!
# The four bounds in degree twenty-two

The outer order divides four, so the small-action estimate
applies even to the full automorphism group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

open Primitive Factors

theorem small_test [Finite G] [Nontrivial G] (bound : Nat.card (MulAut G) ≤ 2^21) : Threshold.Test G := by
  refine ⟨1,bound.trans ?_⟩
  exact (by decide : 2^21 ≤ (2^40)^40).trans
    (Nat.pow_le_pow_left (le_max_left _ _) 40)

theorem small_component [Finite G] [IsSimpleGroup G]
    (bound : Nat.card (MulAut G) ≤ 2^21) (na : Diagonal.Nonabelian G)
    (J : Subgroup (MulAut G)) (h : ContainsInner J)
    (B : Subgroup J) (miss : ¬ (Primitive.inside h).range ≤ B) :
    ComponentCost (Nat.card (J ⧸ B)) (bits J) := by
  have e := coset_degree h na miss
  rw [B.index_eq_card] at e
  apply Index.small_action (toPermHom J (J ⧸ B)) (coset_faithful h miss) e
  have s := monotone Nat.card_pos ((Nat.card_le_card_of_injective _ J.subtype_injective).trans bound)
  rw [lg_pow,show lg 2 = 1 by simp [lg],mul_one] at s
  norm_num at s
  exact s.trans (by norm_num)

theorem soluble_at_four {A : Type v} [Group A] [Finite A] (d : Nat.card A ∣ 4) :
    IsSolvable A := by
  obtain ⟨k,_,t⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show Nat.card A ∣ 2^2 from d)
  haveI := (IsPGroup.of_card t).isNilpotent
  infer_instance

namespace Plane
variable (D : Plane G X)
include D
variable [Finite X]
variable [Finite G] [FaithfulSMul G X]

theorem outer : IsSolvable (Out G) := soluble_at_four D.out_dvd

theorem automorphisms : Nat.card (MulAut G) ≤ 2^21 := by
  have c : Nat.card (inners G) = Nat.card G :=
    (Nat.card_congr (MonoidHom.ofInjective D.recognized.conj_injective).toEquiv).symm
  have l := Nat.le_of_dvd (by decide : 0 < 4) D.out_dvd
  rw [←(inners G).index_mul_card,c,D.order,Subgroup.index_eq_card]
  exact (Nat.mul_le_mul_right _ l).trans (by decide : 4*443520 ≤ 2^21)

theorem test [Nontrivial G] : Threshold.Test G :=
  small_test D.automorphisms

theorem component [IsSimpleGroup G] (na : Diagonal.Nonabelian G)
    (J : Subgroup (MulAut G)) (h : ContainsInner J)
    (B : Subgroup J) (miss : ¬ (Primitive.inside h).range ≤ B) :
    ComponentCost (Nat.card (J ⧸ B)) (bits J) :=
  small_component D.automorphisms na J h B miss

end Plane

end QIso.Supplement.Witt
