import Supplement.Octads.Free

/-!
# The order of the pointwise block stabilizer divides sixteen

Use the orbits on the complement, without assuming transitivity.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} {r : ℕ} [MulAction G X] {S : Octads X r}

namespace Preserves
variable (d : Preserves G S) {A B C T : Set X} {x y : X} {g : G}
include d
variable [Finite X] [FaithfulSMul G X]

theorem kernel (b : B ∈ S.blocks) : Nat.card (fixingSubgroup G B) ∣ 16 := by
  let F := fixingSubgroup G B
  let Y := SubMulAction.ofFixingSubgroup G B
  have h (x : Y) : stabilizer F x = ⊥ := by
    apply bot_unique
    intro a m
    have u : a.val • x.val = x.val :=
      congrArg Subtype.val (mem_stabilizer_iff.mp m)
    exact Subgroup.mem_bot.mpr (Subtype.ext (d.free b x.property
      ((mem_fixingSubgroup_iff G).mp a.property) u))
  have k := Nat.card_congr (selfEquivOrbitsQuotientProd h)
  rw [Nat.card_prod,show Nat.card Y = 16 from S.outside b] at k
  exact dvd_of_mul_left_eq _ k.symm

end Preserves

end QIso.Supplement.Witt
