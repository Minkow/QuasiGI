import Supplement.RootSplit.Double
import Supplement.RootSplit.Reverse
import Supplement.RootTrace.Triality

/-!
# The split orientation with no prescribed commutator constants

A nonvanishing bracket on the short pair gives the regular
action. Otherwise the characteristic is three. The long
pair then decides between the reversed action and two
independent directions.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open Multiplicative

variable {P : Coordinates F F G}
namespace Apartment
variable (S : Apartment P) (cube : ∀ x, P.down x = x^3)
include S
include cube
variable [Finite F] [Finite G]

theorem split_data : RootData F F G := by
  by_cases h : ∀ x y, Commute (P.C x) (P.D y)
  · have p := S.char_three (S.additive_of_cd h)
    by_cases k : ∀ x y, Commute (P.E x) (P.Z y)
    · exact Or.inr ⟨rfl,p,⟨S.doubled cube h k⟩⟩
    exact Or.inl ⟨Or.inl rfl,⟨S.reversed cube h k⟩⟩
  exact Or.inl ⟨Or.inl rfl,⟨S.regular h⟩⟩

end Apartment

namespace Relations

theorem split_model [Finite F] [Finite G] {C : Coroots (Edge.split F) G}
    (R : Relations C) (s : 2 < Nat.card F) : RootModel G :=
  R.model s ((Apartment.split C R s).split_data (fun _ => rfl))

end Relations

end QIso.Supplement.Hexagon
