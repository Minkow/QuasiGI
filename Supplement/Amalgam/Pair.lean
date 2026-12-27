import Supplement.Amalgam.Minimum
import Supplement.Lattice.Degree

/-!
# Two roots of inner product zero or minus one are simultaneously simple

Once one is simple, a descent of the other either leaves
the first fixed or gives a two-reflection step to a new
simple root. Both alternatives shorten a minimal pair.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SimplyLaced
open Finset
universe u
variable {I : Type u}

namespace Form
variable (P : Form I) [Fintype I] {x y : Vector I}

variable {P}

theorem Shortest.other {i : I} (s : P.Shortest (simple i) y)
    (o : P.Obtuse) (t : P.Pos y) (k : -1 ≤ P.B (simple i) y) (h : P.B (simple i) y ≤ 0) :
    ∃ j, y = simple j := by
  by_contra! n
  obtain ⟨j,a,q⟩ := t.descend o n
  have d : i ≠ j := by rintro rfl; omega
  have w : P.word [j] y = y-simple j := by
    rw [word_cons,word_nil,reflect_def,a,one_smul]
  rcases P.entries o d with e|e
  · have m : P.word [i,j] (simple i) = simple j := by
      rw [word_cons,word_cons,word_nil,P.reflect_edge (P.edge_symm e),map_add,
        P.reflect_self,P.reflect_edge e,add_comm (simple j),neg_add_cancel_left]
    have v : P.word [i,j] y = P.reflect i (y-simple j) := by rw [word_cons,w]
    have b : P.B (simple i) (y-simple j) = P.B (simple i) y + 1 := by
      rw [map_sub,show P.B (simple i) (simple j) = -1 from e,sub_neg_eq_add]
    have g : y-simple j ≠ simple i := by intro f; rw [f,P.base] at b; omega
    have z := s [i,j] (m.symm ▸ P.simple_pos j) (v.symm ▸ q.reflected o g)
    rw [m,v,ht_reflect,b,ht_sub,ht_simple,ht_simple] at z
    omega
  have m : P.word [j] (simple i) = simple i := P.reflect_zero ((P.symm _ _).trans e)
  have z := s [j] (m.symm ▸ P.simple_pos i) (w.symm ▸ q)
  rw [m,w,ht_sub,ht_simple,ht_simple] at z
  omega

variable (P)

theorem pair_word (o : P.Obtuse) (r : P.Root x) (t : P.Root y) (k : -1 ≤ P.B x y)
    (h : P.B x y ≤ 0) : ∃ l i j, P.word l x = simple i ∧ P.word l y = simple j := by
  obtain ⟨l,u,v,s⟩ := P.minimum_pair o r t k
  rw [←P.word_pair l] at k h
  rcases s.one_side o u v k with ⟨i,e⟩|⟨j,e⟩
  · rw [e] at k h s
    obtain ⟨j,a⟩ := s.other o v k h
    exact ⟨l,i,j,e,a⟩
  have a := s.symm
  rw [P.symm,e] at k h
  rw [e] at a
  obtain ⟨i,b⟩ := a.other o u k h
  exact ⟨l,i,j,b,e⟩

end Form

end QIso.Supplement.SimplyLaced
