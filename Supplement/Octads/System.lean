import Supplement.WittAction.Action

/-!
# The large Witt system and its first two derivatives

The parameter is the strength minus three. A block has three
points beyond a determining set. The ambient set has sixteen
points outside a block.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {X : Type u} {r : ℕ}

structure Octads (X : Type u) (r : ℕ) where
  size : Nat.card X = r + 22
  blocks : Set (Set X)
  card : ∀ {B}, B ∈ blocks → B.ncard = r + 6
  through : ∀ {A : Set X}, A.ncard = r + 3 → ∃! B, B ∈ blocks ∧ A ⊆ B

namespace Octads
variable (S : Octads X r) {A B C T : Set X} {x y : X}

theorem agree (b : B ∈ S.blocks) (c : C ∈ S.blocks) (a : A.ncard = r + 3)
    (p : A ⊆ B) (q : A ⊆ C) : B = C :=
  (S.through a).unique ⟨b,p⟩ ⟨c,q⟩

theorem intersection (b : B ∈ S.blocks) (c : C ∈ S.blocks) (n : B ≠ C) :
    (B ∩ C).ncard ≤ r + 2 := by
  by_contra! h
  obtain ⟨A,u,t⟩ := Set.exists_subset_card_eq (by omega : r+3 ≤ (B ∩ C).ncard)
  exact n (S.agree b c t (u.trans Set.inter_subset_left) (u.trans Set.inter_subset_right))

def pencil (A : Set X) : Set (Set X) := {B | B ∈ S.blocks ∧ A ⊆ B}

variable [Finite X]

theorem line (a : A.ncard = r + 2) (p : x ∉ A) : ∃ B : S.pencil A, x ∈ B.val := by
  have t : (insert x A).ncard = r + 3 := by
    rw [Set.ncard_insert_of_notMem p,a]
  obtain ⟨B,⟨b,u⟩,_⟩ := S.through t
  exact ⟨⟨B,b,(Set.insert_subset_iff.mp u).2⟩,(Set.insert_subset_iff.mp u).1⟩

theorem same_line (a : A.ncard = r + 2) (p : x ∉ A)
    {B C : S.pencil A} (b : x ∈ B.val) (c : x ∈ C.val) : B = C := by
  apply Subtype.ext
  exact S.agree B.property.1 C.property.1 (A := insert x A)
    (by rw [Set.ncard_insert_of_notMem p,a])
    (Set.insert_subset_iff.mpr ⟨b,B.property.2⟩)
    (Set.insert_subset_iff.mpr ⟨c,C.property.2⟩)

end Octads

end QIso.Supplement.Witt
