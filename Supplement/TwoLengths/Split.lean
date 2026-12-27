import Supplement.TwoLengths.Prices
import Supplement.TwoLengths.Edge

/-!
# Split parameters, including the binary field

Over the field of two elements there is no diagonal hypothesis.
The height condition and changes of chamber supply precisely
the extra relations needed for the two-generator proof.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node
variable {F G : Type v} [Field F] [Group G] {P : Frame F F G}

def Split (P : Frame F F G) : Prop := Nontrivial Fˣ → (axes P).Split

theorem automatic [Subsingleton Fˣ] (P : Frame F F G) : Multipliers P := by
  intro i a
  have b : Subsingleton (At F F i)ˣ := by cases i <;> exact inferInstanceAs (Subsingleton Fˣ)
  rw [Subsingleton.elim a 1,Weight.scale_one]
  exact RootSystem.multiplier (P := P) (one_mem _)

theorem Split.weights (c : Split P) : Multipliers P := by
  cases subsingleton_or_nontrivial Fˣ
  · exact automatic P
  exact multipliers (c inferInstance)

namespace Data
variable (T : Data P) [Finite F] [Finite G] [IsSimpleGroup G]
include T

theorem binary [Subsingleton Fˣ] : ∃ x y : G, closure {x,y} = ⊤ := by
  have h := automatic P
  have a := T.edge (T.short_le h (ringChar F))
  apply T.rotation.binary a
  have b := T.far_commute h (ringChar F)
  have m := StringLaw.quiet b ((P.axis A).X_mem 1) ((P.axis D).X_mem 1)
  have t := P.cross A D (by intro e; cases e) 1 (-1)
  exact m.mul_right ((m.mul_right t).mul_right m)

theorem split_pair (c : Split P) : ∃ x y : G, closure {x,y} = ⊤ := by
  cases subsingleton_or_nontrivial Fˣ
  · exact T.binary
  exact (c inferInstance).pair T.rotation

theorem split_sizes (c : Split P) :
    ∃ E : Panels.Chambers P (ringChar F), E.Sizes (Nat.card F) 24 4 := by
  letI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  exact T.sizes (ringChar F) c.weights (k := 1) (pow_one _).symm

theorem split_covered (c : Split P) : Panels.Covered G := by
  letI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  exact T.covered (ringChar F) c.weights

end Data

end QIso.Supplement.TwoLengths
