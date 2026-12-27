import Supplement.BinaryStrings.Separation
import Supplement.BinaryStrings.Middle
import Supplement.BinaryStrings.Zero

/-!
# Reflection across the long simple root

The long turn carries the lower short subgroup to the upper
one. Its lower factor is controlled by the reflected inclusion
for the first commutator.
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
variable {P : Frame F K G} (T : Data P)

theorem last_up : move (P.axis B).s (T.U V.shortMinus) = T.U V.shortPlus :=
  T.action B _ V.minus_layer.pos.1

theorem last_down : move (P.axis B).s (T.U V.shortPlus) = T.U V.shortMinus :=
  T.action B _ V.plus_layer.pos.1

variable (h : Multipliers P)

include h in
theorem move_up (a : Fˣ) : move (Pin.turn (P.axis B) a) (T.U V.shortMinus) = T.U V.shortPlus := by
  rw [Pin.turn,move_mul,T.last_up]
  exact (T.chart h).fixes ⟨_,V.plus_layer.pos⟩ ((T.chart h).scale B a)

variable [Finite G] [IsSimpleGroup G] [Finite F] [Finite K] (p : ℕ)
    [CharP F p] [CharP K p]
include h p

theorem end_commute : ⁅(P.axis B).pos,T.U V.shortPlus⁆ = ⊥ := by
  rw [show (P.axis B).pos = T.U (V.e B) from (T.pos B).symm]
  exact T.short_end h p

theorem start_commute : ⁅(P.axis B).negRoot,T.U V.shortMinus⁆ = ⊥ := by
  have e := congrArg (move (P.axis B).s) (T.end_commute h p)
  have r : move (P.axis B).s (P.axis B).pos = (P.axis B).negRoot := (P.axis B).swapped
  rwa [StringLaw.conjugate,r,T.last_down,show move (P.axis B).s ⊥ = ⊥ by
    rw [move,Subgroup.smul_bot]] at e

theorem negative_terms : ⁅(P.axis B).negRoot,T.U V.shortPlus⁆ ≤ T.U V.shortMinus ⊔ T.center := by
  have q : ⁅(P.axis B).pos,T.U V.shortMinus⁆ ≤ T.U V.shortPlus ⊔ T.center := by
    rw [commutator_comm,show (P.axis B).pos = T.U (V.e B) from (T.pos B).symm]
    exact T.short_terms h p
  have e := move_le (P.axis B).s q
  have t : move (P.axis B).s (T.U V.shortPlus ⊔ T.center) =
      move (P.axis B).s (T.U V.shortPlus) ⊔ move (P.axis B).s T.center :=
    Subgroup.map_sup _ _ (MulAut.conj _).toMonoidHom
  have r : move (P.axis B).s (P.axis B).pos = (P.axis B).negRoot := (P.axis B).swapped
  have l : move (P.axis B).s T.center = T.center := T.action B _ V.highest_pos.1
  rwa [StringLaw.conjugate,r,T.last_up,t,T.last_down,l] at e

end Data

end QIso.Supplement.TwoLengths
