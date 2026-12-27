import Supplement.OctagonPairs.Cases
import Supplement.OctagonOuter.Test

/-!
# Degree and order estimates for the eight-root model

Two independent rows give the cubic degree bound. Since the
field has order at least eight, its cube is at least 2^9.
The automorphism estimate uses the opposite stabilizer.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Suzuki Multiplicative
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F} {P : Link S G}
variable [Finite G]

theorem Link.Intervals.power [Finite F] (D : P.Intervals) :
    Fusion.Power G (Nat.card (MulAut G)) := by
  obtain ⟨f⟩ := D.two_rows
  exact f.power (by simp) (field_size S) D.automorphisms

theorem Covered.power (h : Covered G) : Fusion.Power G (Nat.card (MulAut G)) := by
  obtain ⟨K,_,_,_,R,L,D⟩ := h
  exact D.power

end QIso.Supplement.Octagon
