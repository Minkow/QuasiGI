import Supplement.Panels.Four

/-!
# The chamber data needed for the outer group

The positions and root fields are part of the presentation.
Simplicity and two-generation are not required for either conclusion.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Panels
open Subgroup Equiv Hexagon
universe u v
variable {I : Type u} {K : I → Type v} [∀ i, Field (K i)] {G : Type v} [Group G]

def Covered (G : Type v) [Group G] : Prop :=
  ∃ (J : Type) (L : J → Type v) (_ : ∀ j, Field (L j)) (A : Frame J L G)
    (p : ℕ), p.Prime ∧ (Diagram.Small A.adjacent ∨ Nat.card J ≤ 4) ∧
      Nonempty (Chambers A p)

variable [Finite G]

theorem Covered.solvable (h : Covered G) : IsSolvable (Factors.Out G) := by
  obtain ⟨J,L,_,A,p,b,d,⟨D⟩⟩ := h
  letI : Fact p.Prime := ⟨b⟩
  exact d.elim D.outer D.four_outer

theorem Covered.square (h : Covered G) : Nat.card (MulAut G) ≤ Nat.card G^2 := by
  obtain ⟨J,L,_,A,p,b,d,⟨D⟩⟩ := h
  letI : Fact p.Prime := ⟨b⟩
  exact d.elim D.square D.four_square

omit [Finite G] in
theorem Frame.small_of_order [Finite I] (P : Frame I K G)
    (h : Nat.card (Diagram.Leaves P.adjacent) ≤ 4) (r : I → ℕ)
    (t : ∀ i j k, r i ≤ r j → r i ≤ r k → P.adjacent i j → P.adjacent i k → j = k) :
    Diagram.Small P.adjacent := ⟨P.symmetric,Diagram.by_order r t,h⟩

end QIso.Supplement.Panels
