import Supplement.TwoLengths.Chamber

/-!
# The highest-root grading

The first simple coordinate gives the grade. The three
remaining orthogonal coordinates carry the signed permutation
action of the other simple reflections.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

namespace V
open Node

def u (x : V) := x.d-x.a
def v (x : V) := x.c-x.a-x.d
def w (x : V) := 2*x.b-x.a-x.c

theorem orthogonal (x : V) : 2*x.norm = x.a^2 + x.u^2 + x.v^2 + x.w^2 := by
  simp only [norm,u,v,w]
  ring

theorem total (x : V) : 2*x.ht = 11*x.a + 5*x.u + 3*x.v + x.w := by
  simp only [ht,u,v,w]
  ring

theorem determine {x y : V} (a : x.a = y.a) (b : x.u = y.u)
    (c : x.v = y.v) (d : x.w = y.w) : x = y := by
  simp only [u,v,w] at b c d
  ext <;> omega

theorem estimate {x : V} (a : x.root) :
    x.a^2 + x.u^2 + x.v^2 + x.w^2 ≤ 4 := by
  rw [←orthogonal]
  rcases a with h|⟨h,_⟩
  · unfold short at h
    omega
  omega

def highest : V := ⟨2,3,4,2⟩

theorem highest_pos : highest.pos := by
  norm_num [pos,root,short,long,positive,highest,norm]

theorem high_unique {x : V} (a : x.root) (m : 1 < x.a) : x = highest := by
  have q := estimate a
  have ha := sq_nonneg x.u
  have hb := sq_nonneg x.v
  have hc := sq_nonneg x.w
  have b : 4 ≤ x.a^2 := by nlinarith
  have c : x.a = 2 := by nlinarith
  have z : x.u^2 = 0 ∧ x.v^2 = 0 ∧ x.w^2 = 0 := by omega
  simp only [sq_eq_zero_iff] at z
  exact determine (y := highest) c z.1 z.2.1 z.2.2

theorem maximal {x : V} (a : x.root) : x.a ≤ 2 := by
  by_contra n
  have b := high_unique a (by omega)
  rw [b] at n
  exact n le_rfl

end V

end QIso.Supplement.TwoLengths
