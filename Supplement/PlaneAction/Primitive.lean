import Supplement.PlaneAction.Action

/-!
# An index obstruction for the point stabilizer

The stabilizer acts primitively on the remaining letters. A sufficiently
small coset action has a nontrivial kernel by order, so the index would
divide both the kernel order and its index.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

theorem faithful_remainder (G : Type v) [Group G] [MulAction G X]
    [FaithfulSMul G X] (x : X) :
    FaithfulSMul (stabilizer G x) (SubMulAction.ofStabilizer G x) := by
  constructor
  intro g h e
  apply Subtype.ext
  apply eq_of_smul_eq_smul (α := X)
  intro y
  by_cases m : y = x
  · rw [m,mem_stabilizer_iff.mp g.property,mem_stabilizer_iff.mp h.property]
  exact congrArg Subtype.val (e ⟨y,m⟩)

theorem no_stabilizer_index [Finite G] [Finite X] [FaithfulSMul G X] [IsPretransitive G X]
    (t : IsMultiplyPretransitive G X 3) (x : X) (l : 1 < Nat.card X) {p : ℕ}
    (c : p.factorial < Nat.card (stabilizer G x)) (d : p ∣ Nat.card X - 1)
    (f : ¬p*p ∣ Nat.card (stabilizer G x)) (B : Subgroup (stabilizer G x)) :
    B.index ≠ p := by
  intro h
  let N := B.normalCore
  have n : N ≠ ⊥ := by
    intro v
    rw [show N = _ from B.normalCore_eq_ker] at v
    have b := Nat.card_le_card_of_injective _ ((MonoidHom.ker_eq_bot_iff _).mp v)
    rw [Nat.card_perm,←B.index_eq_card,h] at b
    exact c.not_ge b
  let Y := SubMulAction.ofStabilizer G x
  have s : Nat.card Y = Nat.card X - 1 := SubMulAction.nat_card_ofStabilizer_eq G x
  haveI : IsPreprimitive (stabilizer G x) Y :=
    isPreprimitive_of_is_two_pretransitive
      (SubMulAction.ofStabilizer.isMultiplyPretransitive.mp t)
  haveI := faithful_remainder G x
  haveI : IsPretransitive N Y := by
    apply IsQuasiPreprimitive.isPretransitive_of_normal (G := stabilizer G x)
    intro e
    refine n (bot_unique (fun g m => mem_bot.mpr (eq_of_smul_eq_smul (fun z : Y => ?_))))
    rw [one_smul]
    exact (show z ∈ fixedPoints N Y from e.symm ▸ Set.mem_univ z) ⟨g,m⟩
  obtain ⟨⟨y⟩,_⟩ := Nat.card_pos_iff.mp (by omega : 0 < Nat.card Y)
  have b := (stabilizer N y).index_dvd_card
  rw [index_stabilizer_of_transitive,s] at b
  have u : p ∣ N.index := h ▸ index_dvd_of_le B.normalCore_le
  exact f ((mul_dvd_mul u (d.trans b)).trans (dvd_of_eq N.index_mul_card))

namespace Plane
variable (D : Plane G X)
include D
variable [Finite X]
variable [Finite G] [FaithfulSMul G X]

theorem no_seven (x : X) (B : Subgroup (stabilizer G x)) : B.index ≠ 7 := by
  letI := D.transitive
  exact no_stabilizer_index D.three x (by rw [D.size]; decide)
    (by rw [D.point_order]; decide) (by rw [D.size]; decide)
    (by rw [D.point_order]; decide) B

end Plane

end QIso.Supplement.Witt
