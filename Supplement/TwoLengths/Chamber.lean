import Supplement.TwoLengths.Reflection

/-!
# Only a simple root changes sign at its own wall

Deleting the reflected coordinate isolates its contribution
to the norm. If the new coordinate is negative, integrality
and the parity of a long root leave zero norm for the other
three coordinates.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

namespace V
open Node

def coord : Node → V → ℤ
  | A, x => x.a
  | B, x => x.b
  | C, x => x.c
  | D, x => x.d

def omitAt : Node → V → V
  | A, x => ⟨0,x.b,x.c,x.d⟩
  | B, x => ⟨x.a,0,x.c,x.d⟩
  | C, x => ⟨x.a,x.b,0,x.d⟩
  | D, x => ⟨x.a,x.b,x.c,0⟩

def weight : Node → ℤ
  | A | B => 2
  | C | D => 1

theorem delete (i : Node) (x : V) :
    x.norm = (omitAt i x).norm - weight i * coord i x * coord i (s i x) := by
  cases i <;> simp only [norm,omitAt,weight,s,coord] <;> ring

theorem cost {x : V} (a : x.root) (i : Node) (h : 0 < coord i x) :
    0 < weight i * coord i x ∧ x.norm ≤ weight i * coord i x := by
  rcases a with k|⟨k,u,v⟩
  · unfold short at k
    cases i <;> simp only [weight,coord] at * <;> omega
  cases i <;> simp only [weight,coord] at * <;> omega

theorem principal {x : V} (a : x.pos) (i : Node) (h : coord i (s i x) < 0) :
    x = e i := by
  have m := a.2
  unfold positive at m
  have v : 0 < coord i x := by cases i <;> simp only [coord,s] at * <;> omega
  obtain ⟨u,b⟩ := cost a.1 i v
  have q := mul_le_mul_of_nonneg_left (show coord i (s i x) ≤ -1 by omega) u.le
  have z := (omitAt i x).nonnegative
  have d := delete i x
  have y := zero (show (omitAt i x).norm = 0 by linarith only [q,b,d,z])
  have j : coord i (s i x) = -1 := by
    by_contra n
    have k := mul_lt_mul_of_pos_left (show coord i (s i x) < -1 by omega) u
    linarith only [k,b,z,d]
  cases i <;> simp only [coord,s,omitAt] at j y <;> ext <;> simp only [e] <;> omega

theorem pos.reflect {x : V} (a : x.pos) {i : Node} (n : x ≠ e i) : (s i x).pos := by
  have b : 0 ≤ coord i (s i x) := le_of_not_gt fun h => n (principal a i h)
  have t := a.2
  refine ⟨a.1.reflect i,?_⟩
  cases i <;> simp only [s,coord,positive] at t b ⊢ <;> omega

end V

end QIso.Supplement.TwoLengths
