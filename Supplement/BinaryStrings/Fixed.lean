import Supplement.BinaryStrings.Orthogonal
import Supplement.BinaryStrings.LongSide

/-!
# Fixing the unused coordinate

If a reflection preserves a root and its positive group
commutes with that root group, both signs act trivially.
For the long end the required commutation follows from
the two transverse equations.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node ShortPair Multiplicative
variable {F G : Type v} [Field F] [Group G] {P : Frame F F G}
namespace Data
variable (T : Data P)

theorem at_rest {i : Node} {x : V} (a : x.pos) (d : V.s i x = x)
    (q : ⁅T.U (V.e i),T.U x⁆ = ⊥) {u : G} (m : u ∈ T.U x) :
    (∀ t, Commute ((P.axis i).X t) u) ∧ (∀ t, Commute ((P.axis i).Y t) u) := by
  have e : move (P.axis i).s (T.U x) = T.U x :=
    (T.action i _ a.1).trans (congrArg T.U d)
  have k : move (P.axis i).s (P.axis i).pos = (P.axis i).negRoot := (P.axis i).swapped
  rw [show T.U (V.e i) = (P.axis i).pos from T.pos i] at q
  have h := congrArg (move (P.axis i).s) q
  rw [StringLaw.conjugate,k,e,show move (P.axis i).s ⊥ = ⊥ by rw [move,Subgroup.smul_bot]] at h
  exact ⟨fun t => StringLaw.quiet q ((P.axis i).X_mem t) m,
    fun t => StringLaw.quiet h ((P.axis i).Y_mem t) m⟩

theorem stationary {i : Node} {x : V} (a : x.pos) (d : V.s i x = x)
    (q : ⁅T.U (V.e i),T.U x⁆ = ⊥) (b : (At F F i)ˣ)
    {u : G} (m : u ∈ T.U x) : MulAut.conj (Pin.turn (P.axis i) b) u = u := by
  obtain ⟨k,l⟩ := T.at_rest a d q m
  rw [Pin.word]
  exact (((k _).mul_left (l _)).mul_left (k _)).mul_inv_cancel

theorem still {i : Node} {x : V} (a : x.pos) (d : V.s i x = x)
    (q : ⁅T.U (V.e i),T.U x⁆ = ⊥)
    {u : G} (m : u ∈ T.U x) : MulAut.conj (P.axis i).s u = u :=
  Pin.turn_one (P.axis i) ▸ T.stationary a d q 1 m

variable (s : Split P) [CharP F 2] [Finite F] [Finite G] [IsSimpleGroup G]
include s

theorem unused {x : V} (a : x.Layer) (d : x.w = 0) :
    ⁅T.U (V.e B),T.U x⁆ = ⊥ := by
  apply eq_bot_iff.mpr
  apply T.bracket s.weights 2 (V.simple B) a.pos
  exact fun _ m _ t i => (V.over_long a d m t i).elim

end Data

end QIso.Supplement.TwoLengths
