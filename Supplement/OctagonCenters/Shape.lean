import Supplement.RootProjection.Remove
import Supplement.RootProjection.Neighbors

/-!
# The two final coordinates of a commutator with the last center

Once the first two coordinates disappear, the central input
commutes with both surviving groups. The cocycle identity then
forces the middle wing coordinate onto its center.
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

omit [Finite F] [Finite G] in
theorem neighbors34 {x y : G} (a : x ∈ P.B3.pos) (b : y ∈ P.A4.pos) : Commute x y :=
  D.adjacent (by decide : 3+1 < 8) (P.pos3.le a) (D.pos4.le b)

omit [Finite F] [Finite G] in
theorem neighbors45 {x y : G} (a : x ∈ P.A4.pos) (b : y ∈ P.B5.pos) : Commute x y :=
  D.adjacent (by decide : 4+1 < 8) (D.pos4.le a) (D.pos5.le b)

theorem final_two {x y : G} (b : y ∈ P.B5.C.pos) (k : ⁅x,y⁆ ∈ P.band true 3 5) :
    ∃ v ∈ P.B3.C.pos, ∃ w ∈ P.A4.pos, v*w = ⁅x,y⁆ := by
  obtain ⟨v,p,w,q,e⟩ := D.cut (by decide : 3 < 5) (by decide) k
  rw [P.singleton] at q
  have u := P.pos3.ge p
  have d := D.pos4.ge q
  have h : Commute y ⁅x,y⁆ := by
    rw [←e]
    exact (D.last_center b u).mul_right (D.neighbors45 d (P.B5.contained b)).symm
  obtain ⟨s,rfl⟩ := P.B5.C.member b
  have f := square_image (P.B5.C.twice s) h
  obtain ⟨a,rfl⟩ := P.A4.member d
  rw [←e,(D.neighbors34 u d).symm.mul_mul_mul_comm,P.A4.twice,mul_one] at f
  exact ⟨_,P.B3.in_line u f,_,d,e⟩

theorem wing_pair {x y : G} (a : x ∈ P.B1.pos) (b : y ∈ P.B5.C.pos) :
    ∃ v ∈ P.B3.C.pos, ∃ w ∈ P.A4.pos, v*w = ⁅x,y⁆ := by
  apply D.final_two b
  obtain ⟨t,c,rfl⟩ := P.B5.is_square b
  have k := commutator_le.mp (D.inside true (by decide : 1 < 5) (by decide)) _
      (P.pos1.le a) _ (D.pos5.le c)
  obtain ⟨v,u,w,e,g⟩ := D.doubled (by decide : 2 < 5) (by decide) (D.pos5.le c) k
  obtain ⟨s,rfl⟩ := P.A2.member (P.pos2.ge u)
  rw [Line.twice,one_mul] at g
  rwa [←g]

end Link.Intervals

end QIso.Supplement.Octagon
