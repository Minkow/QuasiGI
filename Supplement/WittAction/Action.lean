import Supplement.PrimeNormalizer.Large
import Supplement.PrimeNormalizer.Subgroups
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# Two actions with tuple stabilizers of order forty-eight

The common argument uses only the degree, the order and
transitivity on tuples of the indicated length. The order
can in turn be deduced from a preserved design.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

scoped instance sevenPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
scoped instance elevenPrime : Fact (Nat.Prime 11) := ⟨by decide⟩
scoped instance largePrime : Fact (Nat.Prime 23) := ⟨by decide⟩

structure Action (G : Type v) (X : Type u) [Group G] [MulAction G X] : Prop where
  sizes : (Nat.card X = 23 ∧ Nat.card G = 10200960) ∨
    (Nat.card X = 24 ∧ Nat.card G = 244823040)
  tuples : IsMultiplyPretransitive G X (Nat.card X - 19)

namespace Action
variable (D : Action G X)
include D

theorem size : 23 ≤ Nat.card X ∧ Nat.card X ≤ 24 := by
  have h := D.sizes
  omega

theorem divides : Nat.card G ∣ 244823040 := by
  rcases D.sizes with ⟨_,h⟩|⟨_,h⟩ <;> rw [h]
  decide

theorem lower : 10200960 ∣ Nat.card G := by
  rcases D.sizes with ⟨_,h⟩|⟨_,h⟩ <;> rw [h]
  decide

variable [Finite X]

theorem transitive : IsPretransitive G X := by
  letI := D.tuples
  have h := D.size
  haveI : IsMultiplyPretransitive G X 2 :=
    isMultiplyPretransitive_of_le (n := Nat.card X - 19) (by omega) (by omega)
  exact isPretransitive_of_is_two_pretransitive

theorem fixing {U : Set X} (t : U.ncard = Nat.card X - 19) :
    Nat.card (fixingSubgroup G U) = 48 := by
  have d := D.tuples.index_of_fixingSubgroup_mul t
  have k := (fixingSubgroup G U).index_mul_card
  rcases D.sizes with ⟨u,v⟩|⟨u,v⟩
  · have h : (fixingSubgroup G U).index = 212520 := by
      rw [u] at d
      exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos 19) (d.trans (by decide))
    rw [v,h] at k
    omega
  have h : (fixingSubgroup G U).index = 5100480 := by
    rw [u] at d
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos 19) (d.trans (by decide))
  rw [v,h] at k
  omega

end Action

end QIso.Supplement.Witt
