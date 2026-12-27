import Supplement.ShortPairs.Direction
import Supplement.ShortPairs.String
import Supplement.RootCone.Separate

/-!
# The middle and both ends of the short string

The same separating group contains the initial long root
and the upper short root. Its intersection with the highest
root group is trivial.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node
variable {F K G : Type v} [Field F] [Field K] [Group G]
namespace Data
variable {P : Frame F K G} (T : Data P) (h : Multipliers P)
  [Finite G] [IsSimpleGroup G] [Finite F] [Finite K] (p : ℕ) [CharP F p] [CharP K p]
include h p

theorem double :
    DoubleString (direction P) (T.U (V.e B)) (T.U V.shortPlus) T.center := by
  obtain ⟨L,d,k⟩ := T.wing h p
  have b := k _ (V.simple B) (by decide)
  have s := k _ V.plus_layer.pos (by decide)
  refine ⟨eq_bot_iff.mpr ((inf_le_inf_right _ (sup_le b s)).trans_eq d),
    T.central (V.simple B),T.central V.plus_layer.pos,?_,?_,?_,
    T.direction_up,T.direction_down,T.direction_side⟩
  · rw [T.direction_pos]
    exact T.central V.minus_layer.pos
  · rw [T.direction_pos]
    exact T.short_terms h p
  rw [T.direction_pos]
  exact T.central_range h p V.minus_layer V.plus_layer

end Data

end QIso.Supplement.TwoLengths
