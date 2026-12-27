import Supplement.OctagonCenters.First

/-!
# Transport of the vanishing commutator

The two reflections suffice. The last step uses the pointwise
fixation of the middle central parameter.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Suzuki
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F} {P : Link S G}

namespace Link.Intervals
variable (D : P.Intervals)
include D
variable [Finite F] [Finite G]

theorem upper_comm {x y : G} (a : x ∈ P.B5.C.pos) (b : y ∈ P.A2.pos) : Commute x y := by
  obtain ⟨t,rfl⟩ := P.B5.C.member a
  obtain ⟨u,rfl⟩ := P.A2.member b
  have h := (D.low_comm (P.B1.C.mem t) (P.A4.mem u)).map (MulAut.conj P.B.s)
  rw [A4,Line.at_shift,←MulAut.mul_apply,←map_mul,P.B.involution,map_one,
    MulAut.one_apply] at h
  exact h

theorem far_comm {x y : G} (a : x ∈ P.A0.pos) (b : y ∈ P.B3.C.pos) : Commute x y := by
  obtain ⟨t,rfl⟩ := P.A0.member a
  obtain ⟨u,rfl⟩ := P.B3.C.member b
  have h := (D.upper_comm (P.B5.C.mem u) (P.A2.mem t)).symm.map (MulAut.conj P.A.s)
  rw [A2,Line.at_shift,←MulAut.mul_apply,←map_mul,show P.A.s*P.A.s = 1 from P.square true,
    map_one,MulAut.one_apply] at h
  change Commute (P.A6.X t) (P.B3.C.X u) at h
  have q := h.map (MulAut.conj P.B.s)
  rw [A6,Line.at_shift,←MulAut.mul_apply,←map_mul,P.B.involution,map_one,
    MulAut.one_apply,D.fixed] at q
  exact q

end Link.Intervals

end QIso.Supplement.Octagon
