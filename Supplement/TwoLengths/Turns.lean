import Supplement.TwoLengths.Coxeter
import Supplement.TwoLengths.Faces

/-!
# Two turns which preserve the complementary positive roots

The product at A and D sends these simple groups to their
negatives. The three turns at C and D send those two groups
to the opposite ones in reverse order.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

namespace V
open Node

theorem far {x : Positive} (m : x ∈ Positive.high) :
    (s A (s D x.val)).pos := by
  have a := Positive.separate m
  have n : x.val ≠ e D := fun k => by simp [k,e] at a
  have b : s D x.val ≠ e A := by
    intro k
    simp only [s,e,V.mk.injEq] at k
    exact a.elim (fun h => h k.2.1) (fun h => h k.2.2.1)
  exact (x.property.reflect n).reflect b

theorem near {x : Positive} (m : x ∈ Positive.high) (n : x ≠ Positive.sum) :
    (s C (s D (s C x.val))).pos := by
  have a := Positive.edge m n
  have u : x.val ≠ e C := fun k => by simp [k,e] at a
  have v : s C x.val ≠ e D := by
    intro k
    simp only [s,e,V.mk.injEq] at k
    exact a.elim (fun h => h k.1) (fun h => h k.2.1)
  have w : s D (s C x.val) ≠ e C := by
    intro k
    simp only [s,e,V.mk.injEq] at k
    exact a.elim (fun h => h k.1) (fun h => h k.2.1)
  exact ((x.property.reflect u).reflect v).reflect w

end V

open Node
variable {F K G : Type v} [Field F] [Field K] [Group G]
namespace Data
variable {P : Frame F K G} (T : Data P)

def far (P : Frame F K G) := (P.axis A).s * (P.axis D).s
def near (P : Frame F K G) := (P.axis C).s * ((P.axis D).s * (P.axis C).s)

theorem action_far {x : V} (h : x.root) :
    move (far P) (T.U x) = T.U (V.s A (V.s D x)) := by
  rw [far,move_mul,T.action _ _ h,T.action _ _ (h.reflect D)]

theorem action_near {x : V} (h : x.root) :
    move (near P) (T.U x) = T.U (V.s C (V.s D (V.s C x))) := by
  rw [near,move_mul,move_mul,T.action _ _ h,T.action _ _ (h.reflect C),
    T.action _ _ ((h.reflect C).reflect D)]

include T

theorem far_pos : move (far P) (P.pos A) = P.neg A ∧ move (far P) (P.pos D) = P.neg D := by
  rw [←T.pos,←T.pos,←T.neg,←T.neg,T.action_far (V.simple A).1,T.action_far (V.simple D).1]
  exact ⟨rfl,rfl⟩

theorem near_pos : move (near P) (P.pos C) = P.neg D ∧ move (near P) (P.pos D) = P.neg C := by
  rw [←T.pos,←T.pos,←T.neg,←T.neg,T.action_near (V.simple C).1,T.action_near (V.simple D).1]
  exact ⟨rfl,rfl⟩

theorem near_sum : move (near P) (T.U Positive.sum.val) = T.U (-Positive.sum.val) :=
  T.action_near Positive.sum.property.1

end Data

end QIso.Supplement.TwoLengths
