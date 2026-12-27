import Supplement.WittDegree.Budget
import Supplement.Primitive.Inner
import Supplement.Threshold.Tests

/-!
# Four reductions from the action on twenty-four letters

The degree argument applies to any faithful transitive action of
a subgroup containing the inner group. No particular extension of
an action of the simple group is assumed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon Primitive Factors
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

namespace Action
variable (D : Action G X)
include D
variable [Finite G] [Finite X] [FaithfulSMul G X]

theorem automorphisms : Nat.card (MulAut G) ∣ 2 * Nat.card G := by
  let P : Sylow 23 G := Classical.choice inferInstance
  exact D.recognized.aut D.size.2 P (D.one_large P) (D.norm_large P)

theorem outer : IsSolvable (Out G) := D.recognized.soluble D.automorphisms

theorem test [Nontrivial G] : Threshold.Test G := by
  have d := D.automorphisms.trans (Nat.mul_dvd_mul_left 2 D.divides)
  refine ⟨1,(Nat.le_of_dvd (by decide) d).trans ?_⟩
  exact (by decide : 2*244823040 ≤ (2^40)^40).trans
    (Nat.pow_le_pow_left (le_max_left _ _) 40)

theorem component (J : Subgroup (MulAut G)) (h : ContainsInner J)
    (Y : Type w) [MulAction J Y] [IsPretransitive J Y] [Finite Y] [FaithfulSMul J Y] :
    ComponentCost (Nat.card Y) (bits J) := by
  have p : Function.Injective (Primitive.inside h) :=
    fun _ _ e => D.recognized.conj_injective (congrArg Subtype.val e)
  have s := D.lower.trans (card_dvd_of_injective _ p)
  have d := J.card_subgroup_dvd_card.trans
    (D.automorphisms.trans (Nat.mul_dvd_mul_left 2 D.divides))
  apply Witt.cost Y ((by decide : 23 ∣ 10200960).trans s) d
  exact fun _ t => normalizer23 (D.recognized.letters.comp J.subtype)
    (D.recognized.injective.comp J.subtype_injective) D.size.2 t

end Action

end QIso.Supplement.Witt
