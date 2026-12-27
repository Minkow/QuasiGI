import Supplement.TwoLengths.Split

/-!
# A uniform split Cartan relation

If the unit group is trivial, all four parameters and all
multipliers are one. This gives the Cartan relation even
though the binary presentation imposes none.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node
variable {F G : Type v} [Field F] [Group G] {P : Frame F F G}

theorem unit_weight [Subsingleton Fˣ] (R S : Axis F G) (a b : Fˣ) :
    Weight R (S.scale a) b := by
  rw [Subsingleton.elim a 1,Weight.scale_one,Subsingleton.elim b 1]
  constructor <;> intro x <;> simp

theorem Split.all (c : Split P) : (axes P).Split := by
  cases subsingleton_or_nontrivial Fˣ
  · constructor <;> intro a <;> constructor <;> exact unit_weight _ _ _ _
  exact c inferInstance

end QIso.Supplement.TwoLengths
