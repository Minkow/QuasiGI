import Supplement.LongCycle.Design

/-!
# Lines avoiding a given second point

Two points of a derived plane can be separated by a block.
Two different blocks sharing a point meet in a pair.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {X : Type u} [Finite X]

namespace Octads
variable (S : Octads X 0) {x y : X} {B C : Set X}
include S

theorem avoid (e : x ≠ y) : ∃ B ∈ S.blocks, x ∈ B ∧ y ∉ B := by
  have j := Set.ncard_add_ncard_compl ({x,y} : Set X)
  rw [Set.ncard_pair e,S.size] at j
  obtain ⟨z,h⟩ := (Set.ncard_pos (Set.toFinite _)).mp
    (by omega : 0 < ({x,y} : Set X)ᶜ.ncard)
  have u : z ≠ x ∧ z ≠ y := not_or.mp h
  have a := Set.ncard_pair u.1
  have b : y ∉ ({z,x} : Set X) := not_or.mpr ⟨Ne.symm u.2,Ne.symm e⟩
  obtain ⟨B,l⟩ := S.line a b
  obtain ⟨w,m⟩ := Set.nonempty_coe_sort.mp (Nat.card_pos_iff.mp
    (by rw [S.outside B.property.1]; decide : 0 < Nat.card (B.valᶜ : Set X))).1
  have v : w ∉ ({z,x} : Set X) := fun h => m (B.property.2 h)
  obtain ⟨C,k⟩ := S.line a v
  refine ⟨C.val,C.property.1,C.property.2 (by simp),fun n => m ?_⟩
  rwa [S.same_line a b l n]

theorem even_meet (b : B ∈ S.blocks) (c : C ∈ S.blocks)
    (h : x ∈ B ∩ C) : (B ∩ C).ncard = 2 ∨ (B ∩ C).ncard = 6 := by
  by_cases v : C ⊆ B
  · right
    rw [Set.inter_eq_self_of_subset_right v,S.card c]
  obtain ⟨z,u,w⟩ := Set.not_subset.mp v
  exact Or.inl (S.meet b c (Set.ncard_singleton x) (Set.singleton_subset_iff.mpr h) u w)

end Octads

end QIso.Supplement.Witt
