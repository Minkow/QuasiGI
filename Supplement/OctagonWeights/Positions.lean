import Supplement.OctagonWeights.Line
import Supplement.EightRoots.Arc

/-!
# Coordinates counted from the linear panel

Even positions are additive. The odd positions have a pos1,
central coordinate. All lines are actual conjugates of the two
given rank-one subgroups.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Suzuki
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F}

namespace Wing
variable (B : Wing S G)

def shiftBy (g : G) : Wing S G where
  j := (MulAut.conj g).toMonoidHom.comp B.j
  faithful := (MulAut.conj g).injective.comp B.faithful

theorem at_shift (g : G) (p : F × F) :
    (B.shiftBy g).X p = MulAut.conj g (B.X p) := rfl

theorem shifted (g : G) : (B.shiftBy g).pos = move g B.pos := by
  apply le_antisymm
  · intro x h
    obtain ⟨p,rfl⟩ := (B.shiftBy g).member h
    exact move_intro g (B.mem p)
  rintro _ ⟨x,h,rfl⟩
  obtain ⟨p,rfl⟩ := B.member h
  exact (B.shiftBy g).mem p

theorem shift_C (g : G) : (B.shiftBy g).C = B.C.shiftBy g := rfl

end Wing

namespace Link
variable (P : Link S G)

def A0 := straight P.A
def A6 := P.A0.shiftBy P.B.s
def A2 := P.A6.shiftBy P.A.s
def A4 := P.A2.shiftBy P.B.s

def B1 := P.B.shiftBy P.A.s
def B5 := P.B1.shiftBy P.B.s
def B3 := P.B5.shiftBy P.A.s

def R := P.root true

theorem pos0 : P.A0.pos = P.R 0 := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact P.A.X_mem x.toAdd
  rintro _ ⟨x,rfl⟩
  exact P.A0.mem x

theorem pos1 : P.B1.pos = P.R 1 := P.B.shifted _
theorem pos2 : P.A2.pos = P.R 2 := by
  rw [A2,Line.shifted,A6,Line.shifted,P.pos0]
  rfl
theorem pos3 : P.B3.pos = P.R 3 := by
  rw [B3,Wing.shifted,B5,Wing.shifted,P.pos1]
  rfl

variable {P}

namespace Arc
variable (D : P.Arc)
include D

theorem pos5 : P.B5.pos = P.R 5 := by
  rw [B5,Wing.shifted,P.pos1,R,D.reverse true (show 5 < 8 by decide)]
  rfl

theorem pos6 : P.A6.pos = P.R 6 := by
  rw [A6,Line.shifted,P.pos0,R,D.reverse true (show 6 < 8 by decide)]
  rfl

theorem pos4 : P.A4.pos = P.R 4 := by
  rw [A4,Line.shifted,P.pos2,R,D.reverse true (show 4 < 8 by decide)]
  rfl

theorem reflected_middle : move P.B.s P.B3.pos = P.B3.pos := by
  rw [P.pos3,R]
  conv_rhs => rw [D.reverse true (show 3 < 8 by decide)]
  rfl

end Arc
end Link

end QIso.Supplement.Octagon
