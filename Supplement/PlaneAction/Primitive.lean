import Supplement.PlaneAction.Action

/-!
# A prime index obstruction for the point stabilizer

The stabilizer acts primitively on the remaining letters. A degree
seven coset action has a nontrivial kernel by order, so seven would
divide both the kernel order and its index.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

namespace Plane
variable (D : Plane G X)
include D
variable [Finite X]
variable [Finite G] [FaithfulSMul G X]

theorem no_seven (x : X) (B : Subgroup (stabilizer G x)) : B.index ≠ 7 := by
  intro h
  let N := B.normalCore
  have n : N ≠ ⊥ := by
    intro t
    rw [show N = _ from B.normalCore_eq_ker] at t
    have l := Nat.card_le_card_of_injective _ ((MonoidHom.ker_eq_bot_iff _).mp t)
    rw [D.point_order,Nat.card_perm,←B.index_eq_card,h] at l
    exact (by decide : ¬20160 ≤ Nat.factorial 7) l
  letI := D.transitive
  let Y := SubMulAction.ofStabilizer G x
  have s : Nat.card Y = 21 := by rw [SubMulAction.nat_card_ofStabilizer_eq,D.size]
  haveI : IsPreprimitive (stabilizer G x) Y :=
    isPreprimitive_of_is_two_pretransitive
      (SubMulAction.ofStabilizer.isMultiplyPretransitive.mp D.three)
  haveI : IsPretransitive N Y := by
    apply IsQuasiPreprimitive.isPretransitive_of_normal (G := stabilizer G x)
    intro e
    refine n (bot_unique (fun g m => mem_bot.mpr (Subtype.ext (eq_of_smul_eq_smul (fun y : X => ?_)))))
    rw [Subgroup.coe_one,one_smul]
    by_cases r : y = x
    · rw [r]; exact mem_stabilizer_iff.mp g.property
    let z : Y := ⟨y,r⟩
    have d : z ∈ fixedPoints N Y := e.symm ▸ Set.mem_univ z
    exact congrArg Subtype.val (d ⟨g,m⟩)
  obtain ⟨⟨y⟩,_⟩ := Nat.card_pos_iff.mp (by rw [s]; decide : 0 < Nat.card Y)
  have b := (stabilizer N y).index_dvd_card
  rw [index_stabilizer_of_transitive,s] at b
  have u : 7 ∣ N.index := h ▸ index_dvd_of_le B.normalCore_le
  have l := mul_dvd_mul u ((by decide : 7 ∣ 21).trans b)
  rw [N.index_mul_card,D.point_order] at l
  exact (by decide : ¬7 * 7 ∣ 20160) l

end Plane

end QIso.Supplement.Witt
