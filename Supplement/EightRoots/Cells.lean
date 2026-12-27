import Supplement.EightRoots.Fold

/-!
# The two possible cells after a crossing

If the displacement fixes the next positive group, it crosses
unchanged. At a descent, a nonidentity translation is first
converted to an opposite translation.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F}

namespace Link
variable (P : Link S G)

def cell (w : G) : Set G := {x | ∃ b ∈ P.borel, ∃ c ∈ P.borel, b*w*c = x}

theorem contains (w : G) : w ∈ P.cell w :=
  ⟨1,P.borel.one_mem,1,P.borel.one_mem,by simp⟩

theorem absorb {w x y z : G} (m : x ∈ P.cell w) (l : y ∈ P.borel) (r : z ∈ P.borel) :
    y*x*z ∈ P.cell w := by
  obtain ⟨b,h,c,k,rfl⟩ := m
  exact ⟨_,mul_mem l h,_,mul_mem k r,by simp only [mul_assoc]⟩

theorem left {w x y : G} (l : y ∈ P.borel) (m : x ∈ P.cell w) : y*x ∈ P.cell w :=
  by simpa using P.absorb m l P.borel.one_mem

theorem back {w x : G} (m : x ∈ P.cell w) {y : G} (r : y ∈ P.borel) : x*y ∈ P.cell w :=
  by simpa using P.absorb m P.borel.one_mem r

theorem transfer {w r : G} (e : r ∈ move w P.U) (b : G) :
    b*r*w ∈ P.cell (b*w) := by
  have k := P.back (P.contains (b*w)) (P.U_le (move_mem.mp e))
  simpa only [←mul_assoc,mul_inv_cancel_right] using k

theorem initial : P.cell 1 = P.borel := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨b,h,c,k,rfl⟩
    rw [mul_one]
    exact P.borel.mul_mem h k
  exact fun t => ⟨x,t,1,P.borel.one_mem,by simp⟩

end Link

namespace Link.Intervals
variable {P : Link S G} (D : P.Intervals) [Finite F] [Finite G]
include D

theorem cross {w x : G} (i : Bool) (m : x ∈ P.cell w)
    (side : P.pos i ≤ move w P.U ∨ P.neg i ≤ move w P.U) :
    P.turn i * x ∈ P.cell (P.turn i*w) ∪ P.cell w := by
  obtain ⟨b,h,c,k,rfl⟩ := m
  obtain ⟨a,t,r,y,e⟩ := D.isolate i h
  rw [←mul_assoc,←mul_assoc,e]
  by_cases z : r = 1
  · left
    rw [z,mul_one,mul_assoc a]
    exact P.absorb (P.contains _) t k
  rcases side with j|j
  · left
    rw [mul_assoc a,mul_assoc a]
    exact P.back (P.left t (P.transfer (j y) _)) k
  obtain ⟨d,u,v,q,g⟩ := D.peel i y z
  right
  rw [mul_assoc a,g,←mul_assoc a,mul_assoc (a*d)]
  have r' : v*w ∈ P.cell w := by simpa only [one_mul] using P.transfer (j q) 1
  exact P.back (P.left (P.borel.mul_mem t u) r') k

end Link.Intervals

end QIso.Supplement.Octagon
