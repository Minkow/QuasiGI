import Supplement.RootProjection.Squares

/-!
# Commuting pairs in the three interior Suzuki groups

The two central lines beside the middle wing commute with that
wing. The central line of the middle wing commutes with both
neighbors as well.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Suzuki
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F} {P : Link S G}

namespace Link.Intervals
variable (D : P.Intervals) [Finite F]
include D

theorem first_center {x y : G} (a : x ∈ P.B1.C.pos) (b : y ∈ P.B3.pos) :
    Commute x y := by
  obtain ⟨v,c,rfl⟩ := P.B1.is_square a
  exact (D.near (j := 1) (by decide) P.pos2 (P.pos1.le c) (P.pos3.le b)).1

theorem first_middle {x y : G} (a : x ∈ P.B1.pos) (b : y ∈ P.B3.C.pos) :
    Commute x y := by
  obtain ⟨v,c,rfl⟩ := P.B3.is_square b
  exact (D.near (j := 1) (by decide) P.pos2 (P.pos1.le a) (P.pos3.le c)).2

theorem last_center {x y : G} (a : x ∈ P.B5.C.pos) (b : y ∈ P.B3.pos) :
    Commute x y := by
  obtain ⟨v,c,rfl⟩ := P.B5.is_square a
  exact (D.near (j := 3) (by decide) D.pos4 (P.pos3.le b) (D.pos5.le c)).2.symm

theorem last_middle {x y : G} (a : x ∈ P.B5.pos) (b : y ∈ P.B3.C.pos) :
    Commute x y := by
  obtain ⟨v,c,rfl⟩ := P.B3.is_square b
  exact (D.near (j := 3) (by decide) D.pos4 (P.pos3.le c) (D.pos5.le a)).1.symm

end Link.Intervals

end QIso.Supplement.Octagon
