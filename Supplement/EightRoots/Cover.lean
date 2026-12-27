import Supplement.EightRoots.Cells
import Supplement.Gallery.Cover

/-!
# The eight-step cover

Crossing a turn at a descent gives either the same chamber
class or its predecessor. At the last step one may use either
orientation. For counting we allow duplicate representatives at
zero and eight.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F} {P : Link S G}

open MulAction

def Link.atlas (P : Link S G) := {x | ∃ i j, j ≤ 8 ∧ x ∈ P.cell (P.word i j)}

namespace Link.Intervals
variable (D : P.Intervals) [Finite F] [Finite G]
include D

theorem fold (i : Bool) {j : ℕ} (k : j < 8) {x : G}
    (m : x ∈ P.cell (P.word i (j+1))) : P.turn i*x ∈ P.atlas := by
  rcases D.cross i m (Or.inr (D.descent i k)) with h|h
  · rw [P.step,←mul_assoc,P.square,one_mul] at h
    exact ⟨!i,j,k.le,h⟩
  exact ⟨i,j+1,k,h⟩

theorem extend (i : Bool) {j : ℕ} (k : j < 8) {x : G}
    (m : x ∈ P.cell (P.word (!i) j)) : P.turn i*x ∈ P.atlas := by
  rcases D.cross i m (Or.inl (D.ascent i k)) with h|h
  · exact ⟨i,j+1,k,h⟩
  exact ⟨!i,j,k.le,h⟩

theorem closed (i : Bool) {x : G} (m : x ∈ P.atlas) : P.turn i*x ∈ P.atlas := by
  obtain ⟨b,j,k,h⟩ := m
  rcases k.eq_or_lt with rfl|t
  · rw [D.complete,←D.complete i] at h
    exact D.fold i (j := 7) (by decide) h
  by_cases e : b = !i
  · subst b
    exact D.extend i t h
  have p : b = i := by cases b <;> cases i <;> simp_all
  subst b
  cases j with
  | zero => exact D.extend i (j := 0) (by decide) h
  | succ j => exact D.fold i (j := j) (by omega) h

theorem cover (x : G) : x ∈ P.atlas := by
  let H := stabilizer G P.atlas
  have b : P.borel ≤ H := by
    intro a t
    apply Gallery.stable
    rintro _ ⟨i,j,k,m⟩
    exact ⟨i,j,k,P.left t m⟩
  have s (i) : P.turn i ∈ H := Gallery.stable (fun _ m => D.closed i m)
  have r (i) : P.pos i ≤ H := (D.pos_le i).trans (P.U_le.trans b)
  have n (i) : P.neg i ≤ H := (move_le _ (r i)).trans (move_iff.mpr (le_normalizer (s i))).le
  have z : x ∈ H := (D.span H r n).ge (mem_top _)
  have e : (1 : G) ∈ P.atlas := ⟨true,0,by decide,P.contains 1⟩
  have a : x*1 ∈ x • P.atlas := Set.mem_smul_set.mpr ⟨1,e,rfl⟩
  rwa [mul_one,mem_stabilizer_iff.mp z] at a

end Link.Intervals

end QIso.Supplement.Octagon
