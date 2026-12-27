import Supplement.OctadAction.Price
import Supplement.OctadAction.Restriction

/-!
# The order up to a small multiplier

For strength at least four only a divisor of 32 remains.
All cardinal identities are multiplicative, including the
formula when the permutation action on a block has a kernel.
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
variable [Finite X] [Finite G] [FaithfulSMul G X]

theorem multiple (t : IsMultiplyPretransitive G X (r+3)) (a : A.ncard = r+3) :
    ∃ m : ℕ, m * Nat.card (fixingSubgroup G A) = 96 ∧
      m ∣ 96 ∧ (1 ≤ r → m ∣ 32) := by
  obtain ⟨B,⟨b,u⟩,_⟩ := S.through a
  let i : block G B → X := Subtype.val
  have e : (i ⁻¹' A).ncard = r+3 := by
    rw [Set.ncard_preimage_of_injective_subset_range
      (show Function.Injective i from Subtype.val_injective) (fun x h => ⟨⟨x,u h⟩,rfl⟩),a]
  have h : Nat.card (block G B) = r+6 := (block_size G B).trans (S.card b)
  have k := d.kernel b
  rw [←block_kernel G B] at k
  obtain ⟨m,v,w,c⟩ := price (d.restrict b t) h e k
  refine ⟨m,?_,w,fun j => c (by omega)⟩
  rw [←pointwise G u (d.fixes b a u)]
  exact v

theorem multiplier (t : IsMultiplyPretransitive G X (r+3)) :
    ∃ m : ℕ, m * Nat.card G * Nat.factorial 19 = 96 * Nat.factorial (r+22) ∧
      m ∣ 96 ∧ (1 ≤ r → m ∣ 32) := by
  obtain ⟨U,_,a⟩ := Set.exists_subset_card_eq (s := Set.univ (α := X))
    (by rw [Set.ncard_univ,S.size]; omega : r+3 ≤ _)
  obtain ⟨m,h,c,v⟩ := d.multiple t a
  refine ⟨m,?_,c,v⟩
  have j := t.index_of_fixingSubgroup_mul a
  rw [S.size,show r+22-(r+3) = 19 by omega] at j
  rw [←(fixingSubgroup G U).card_mul_index,←mul_assoc,h,mul_assoc,j]

end Preserves

end QIso.Supplement.Witt
