import Supplement.OctagonCenters.Last
import Supplement.OctagonCenters.Detection

/-!
# What noncommuting outer centers force

If a square from the first wing moves the last center, the
commutator with a square root has a nonzero linear component.
It is centralized by the other linear group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Suzuki Multiplicative
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F} {P : Link S G}

def Link.Quiet (P : Link S G) : Prop :=
  ∀ x ∈ P.B1.C.pos, ∀ y ∈ P.B5.C.pos, Commute x y

namespace Link.Intervals
variable (D : P.Intervals)
include D

theorem neighbors12 {x y : G} (a : x ∈ P.B1.pos) (b : y ∈ P.A2.pos) : Commute x y :=
  D.adjacent (by decide : 1+1 < 8) (P.pos1.le a) (P.pos2.le b)

theorem neighbors23 {x y : G} (a : x ∈ P.A2.pos) (b : y ∈ P.B3.pos) : Commute x y :=
  D.adjacent (by decide : 2+1 < 8) (P.pos2.le a) (P.pos3.le b)

variable [Finite G] [Finite F]

theorem forces (h : ¬ P.Quiet) :
    ∃ p : F × F, ∃ u : F, ¬ Commute (P.B1.X p) (P.A4.X u) ∧
      ∀ x ∈ P.A2.pos, Commute x (P.A4.X u) := by
  unfold Quiet at h
  push Not at h
  obtain ⟨r,m,y,b,f⟩ := h
  obtain ⟨s,a,rfl⟩ := P.B1.is_square m
  obtain ⟨v,c,w,d,e⟩ := D.wing_pair a b
  obtain ⟨t,rfl⟩ := P.B3.C.member c
  obtain ⟨p,rfl⟩ := P.B1.member a
  obtain ⟨u,rfl⟩ := P.A4.member d
  refine ⟨p,u,fun k => f (square_trivial ?_ ?_),?_⟩
  · rw [←e]
    exact (D.first_middle a c).mul_right k
  · rw [←e,(D.neighbors34 (P.B3.contained c) d).symm.mul_mul_mul_comm,
      Line.twice,Line.twice,one_mul]
  intro x n
  have j := (D.neighbors12 a n).symm
  have g := (D.upper_comm b n).symm
  have q : Commute x ⁅P.B1.X p,y⁆ :=
    ((j.mul_right g).mul_right j.inv_right).mul_right g.inv_right
  have z := (D.neighbors23 n (P.B3.contained c)).inv_right.mul_right q
  rw [←e,inv_mul_cancel_left] at z
  exact z

end Link.Intervals

end QIso.Supplement.Octagon
