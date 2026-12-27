import Supplement.RootCone.Coordinates
import Supplement.RootCone.Separate

/-!
# The first long pair

The simple root at the long end and its complement in the
highest root form a string. An integral functional separates
the complement from the highest root.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

namespace V
open Node

def mate : V := ⟨1,3,4,2⟩

theorem first_layer : (e A).Layer := ⟨simple A,rfl⟩

theorem mate_layer : mate.Layer := by
  constructor
  · norm_num [pos,root,long,short,mate,positive,norm]
  rfl

end V

open Node
variable {F K G : Type v} [Field F] [Field K] [Group G]
namespace Data
variable {P : Frame F K G} (T : Data P)

variable (h : Multipliers P)
include h

theorem center_size : Nat.card T.center = Nat.card F := by
  have d := T.size h ⟨_,V.highest_pos⟩
  have e : V.highest.long := by norm_num [V.highest,V.long,V.norm]
  exact d.trans (if_pos e)

theorem seed_size : Nat.card (T.U V.mate) = Nat.card F := by
  have d := T.size h ⟨_,V.mate_layer.pos⟩
  have e : V.mate.long := by norm_num [V.mate,V.long,V.norm]
  exact d.trans (if_pos e)

variable [Finite G] [IsSimpleGroup G] [Finite F] [Finite K] (p : ℕ)
  [CharP F p] [CharP K p]
include h p

theorem seed : StringPair (F := F) (P.axis A) (T.U V.mate) T.center := by
  obtain ⟨L,d,k⟩ := T.wing h p
  have m := k _ V.mate_layer.pos (by change (1 : ℤ) < 2*1; decide)
  have r : (P.axis A).pos = T.U (V.e A) := (T.pos A).symm
  refine ⟨eq_bot_iff.mpr ((inf_le_inf_right _ m).trans_eq d),T.central V.mate_layer.pos,
    ?_,?_,?_,?_,?_⟩
  · rw [r]
    exact T.central (V.simple A)
  · rw [r]
    exact T.central_range h p V.first_layer V.mate_layer
  · exact T.action A _ V.mate_layer.pos.1
  · exact T.action A _ V.highest_pos.1
  intro a
  exact (T.chart h).fixes ⟨_,V.highest_pos⟩ ((T.chart h).scale A a)

end Data

end QIso.Supplement.TwoLengths
