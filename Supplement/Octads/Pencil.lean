import Supplement.Octads.System

/-!
# At most five blocks through a set of codimension one

The four residual points of each block in the pencil
give disjoint subsets of the twenty remaining points.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {X : Type u} {r : ℕ}

namespace Octads
variable (S : Octads X r) {A B C T : Set X} {x y : X}
variable [Finite X]

theorem pencil_bound (a : A.ncard = r + 2) : Nat.card (S.pencil A) ≤ 5 := by
  have four (B : S.pencil A) : Nat.card (B.val \ A : Set X) = 4 := by
    rw [Nat.card_coe_set_eq,Set.ncard_diff B.property.2,S.card B.property.1,a]
    omega
  let f (B : S.pencil A) := (Finite.equivFinOfCardEq (four B)).symm
  let g (p : S.pencil A × Fin 4) : ↥Aᶜ :=
    ⟨(f p.1 p.2).val,(f p.1 p.2).property.2⟩
  have j : Function.Injective g := by
    rintro ⟨B,i⟩ ⟨C,k⟩ e
    have h : (f B i).val = (f C k).val := congrArg Subtype.val e
    have t : B = C := S.same_line a (f B i).property.2 (f B i).property.1
      (by rw [h]; exact (f C k).property.1)
    subst C
    exact Prod.ext rfl ((f B).injective (Subtype.ext h))
  have d := Nat.card_le_card_of_injective g j
  rw [Nat.card_prod,Nat.card_fin,Nat.card_coe_set_eq (Aᶜ : Set X)] at d
  have m := Set.ncard_add_ncard_compl A
  rw [a,S.size] at m
  omega

theorem outside (b : B ∈ S.blocks) : Nat.card (Bᶜ : Set X) = 16 := by
  have h := Set.ncard_add_ncard_compl B
  rw [S.card b,S.size] at h
  rw [Nat.card_coe_set_eq]
  omega

end Octads

end QIso.Supplement.Witt
