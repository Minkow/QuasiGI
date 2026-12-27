import Supplement.OctadAction.Block

/-!
# Transitivity inside a block

Any permutation sending one ordered determining subset of
a block to another stabilizes the block.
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

theorem restrict (b : B ∈ S.blocks) (t : IsMultiplyPretransitive G X (r+3)) :
    IsMultiplyPretransitive (stabilizer G B) (block G B) (r+3) := by
  let i : block G B ↪ X := ⟨Subtype.val,Subtype.val_injective⟩
  constructor
  intro a z
  obtain ⟨g,h⟩ := exists_smul_eq G (a.trans i) (z.trans i)
  have w (j : Fin (r+3)) : g • (a j).val = (z j).val :=
    congrArg (fun e : Fin (r+3) ↪ X => e j) h
  have e : g • B = B := by
    apply d.stabilizes b ((Set.ncard_range_of_injective (a.trans i).injective).trans
      (Nat.card_fin (r+3)))
    · rintro _ ⟨j,rfl⟩
      exact (a j).property
    rintro _ ⟨j,rfl⟩
    change g • (a j).val ∈ B
    rw [w]
    exact (z j).property
  exact ⟨⟨g,mem_stabilizer_iff.mpr e⟩,DFunLike.ext _ _ fun j => Subtype.ext (w j)⟩

theorem fixes (b : B ∈ S.blocks) (a : A.ncard = r+3) (u : A ⊆ B) :
    fixingSubgroup G A ≤ stabilizer G B := by
  intro g m
  apply mem_stabilizer_iff.mpr
  apply d.stabilizes b a u
  intro x p
  rw [(mem_fixingSubgroup_iff G).mp m x p]
  exact u p

end Preserves

end QIso.Supplement.Witt
