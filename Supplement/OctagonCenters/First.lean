import Supplement.RootProjection.Remove
import Supplement.RootProjection.Neighbors

/-!
# The commutator of the first wing and the middle linear group

The torus fixing the first wing acts on the intervening line
with the linear character and on the input with the nonlinear
weight. What remains has exponent two.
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

theorem first_third {x : G} (a : x ∈ P.B1.pos) (t : F) :
    ⁅x,P.A4.X t⁆ ∈ P.B3.pos := by
  have m : Mismatch S (RingEquiv.refl F) x P.A4 P.A2 (P.band true 3 4) := by
    intro b
    obtain ⟨g,h⟩ := P.characters b⁻¹ b
    refine ⟨g,?_,?_,?_,h.on_band D.toArc (by decide) (by decide)⟩
    · obtain ⟨p,rfl⟩ := P.B1.member a
      rw [h.first_wing,inv_mul_cancel,Units.val_one,stretch_one]
    · intro u
      rw [h.middle_line,map_inv,sq,inv_mul_cancel_left]
    intro u
    rw [h.left_line,map_inv,delta_eq,mul_comm b,inv_mul_cancel_left]
    rfl
  have k (u : F) : ⁅x,P.A4.X u⁆ ∈ P.band true 2 4 :=
    commutator_le.mp (D.inside true (by decide : 1 < 4) (by decide)) _
      (P.pos1.le a) _ (D.pos4.le (P.A4.mem _))
  have d := D.discard_full (by decide : 2 < 4) (by decide) P.pos2 D.pos4.le m k t
  rw [P.singleton] at d
  exact P.pos3.ge d

theorem first_pair {x y : G} (a : x ∈ P.B1.pos) (b : y ∈ P.A4.pos) :
    ⁅x,y⁆ ∈ P.B3.C.pos := by
  obtain ⟨t,rfl⟩ := P.A4.member b
  have c := D.first_third a t
  apply P.B3.in_line c
  exact square_image (P.A4.twice t) (D.adjacent (by decide : 3+1 < 8)
    (P.pos3.le c) (D.pos4.le (P.A4.mem _))).symm

theorem low_comm {x y : G} (a : x ∈ P.B1.C.pos) (b : y ∈ P.A4.pos) : Commute x y := by
  obtain ⟨u,v,rfl⟩ := P.B1.is_square a
  have h := D.first_pair v b
  obtain ⟨t,q⟩ := P.B3.C.member h
  exact square_trivial (D.first_middle v h) (by rw [←q,Line.twice])

end Link.Intervals

end QIso.Supplement.Octagon
