import Supplement.PlaneAction.Bounds

/-!
# A sharply four-transitive action of degree eleven

Both the original action and the point stabilizer in degree
twelve will use these statements. No simplicity assumption
on the point stabilizer is needed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

structure Eleven (G : Type v) (X : Type u) [Group G] [MulAction G X] : Prop where
  size : Nat.card X = 11
  order : Nat.card G = 7920
  four : IsMultiplyPretransitive G X 4

namespace Eleven
variable (D : Eleven G X) [Finite X]
include D

theorem three : IsMultiplyPretransitive G X 3 := by
  letI := D.four
  exact isMultiplyPretransitive_of_le (n := 4) (by decide) (by rw [D.size]; decide)

theorem transitive : IsPretransitive G X := by
  letI := D.four
  letI : IsMultiplyPretransitive G X 2 :=
    isMultiplyPretransitive_of_le (n := 4) (by decide) (by rw [D.size]; decide)
  exact isPretransitive_of_is_two_pretransitive

theorem point_order (x : X) : Nat.card (stabilizer G x) = 720 := by
  letI := D.transitive
  have h := (stabilizer G x).index_mul_card
  rw [index_stabilizer_of_transitive,D.size,D.order] at h
  omega

theorem triple {U : Set X} (t : U.ncard = 3) :
    Nat.card (fixingSubgroup G U) = 8 := by
  have d := D.three.index_of_fixingSubgroup_mul t
  rw [D.size] at d
  have b : (fixingSubgroup G U).index = 990 :=
    Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos 8) (d.trans (by decide))
  have h := (fixingSubgroup G U).index_mul_card
  rw [D.order,b] at h
  omega

theorem sharp {U : Set X} (t : U.ncard = 4) : fixingSubgroup G U = ⊥ := by
  have d := D.four.index_of_fixingSubgroup_mul t
  rw [D.size] at d
  have b : (fixingSubgroup G U).index = 7920 :=
    Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos 7) (d.trans (by decide))
  have h := (fixingSubgroup G U).index_mul_card
  rw [D.order,b] at h
  exact Subgroup.card_eq_one.mp (by omega)

theorem few {g : G} (h : g ≠ 1) :
    Nat.card (Function.fixedPoints (toPermHom G X g)) ≤ 3 := by
  rw [Nat.card_coe_set_eq]
  by_contra! e
  obtain ⟨U,u,t⟩ := Set.exists_subset_card_eq (by omega :
    4 ≤ (Function.fixedPoints (toPermHom G X g)).ncard)
  have b : g ∈ fixingSubgroup G U := fun x => u x.property
  exact h (mem_bot.mp ((D.sharp t).le b))

theorem single [Finite G] {H : Subgroup G} (a : Nat.card H = 5) :
    Nat.card (Fix H X) = 1 := by
  obtain ⟨g,b,rfl⟩ := prime_generator a
  have f := D.few (show g ≠ 1 by intro e; rw [e,orderOf_one] at b; omega)
  rw [←fixed_generator] at f
  have j := (IsPGroup.of_card (p := 5) (n := 1)
    (by rw [pow_one]; exact a)).card_modEq_card_fixedPoints X
  change Nat.card X ≡ Nat.card (Fix (zpowers g) X) [MOD 5] at j
  rw [D.size] at j
  unfold Nat.ModEq at j
  omega

end Eleven

end QIso.Supplement.Witt
