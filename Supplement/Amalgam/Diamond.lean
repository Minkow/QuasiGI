import Supplement.Lattice.Degree
import Supplement.Lattice.Height

/-!
# Two possible last steps in a positive root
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

variable {i j : I}

theorem Pos.lower {P : Form I} (p : P.Pos x) (o : P.Obtuse) (u : P.B (simple i) x = 1) :
    P.Pos (x-simple i) := by
  have n : x ≠ simple i := by rintro rfl; rw [P.base] at u; omega
  have a := p.reflected o n
  rwa [reflect_def,u,one_smul] at a

theorem diamond (o : P.Obtuse) (n : i ≠ j) (r : P.Pos x) (_t : P.Pos y)
    (u : P.B (simple i) x = -1) (v : P.B (simple j) y = -1)
    (m : simple i + x = simple j + y) :
    (P.Edge i j ∧ x = simple j ∧ y = simple i) ∨
      (P.B (simple i) (simple j) = 0 ∧ ∃ z, P.Pos z ∧ x = simple j+z ∧ y = simple i+z ∧
        P.B (simple j) z = -1 ∧ P.B (simple i) z = -1) := by
  have h : P.B (simple j) (simple i+x) = 1 := by rw [m,map_add,P.base,v]; decide
  rcases P.entries o n with e|e
  · have b : simple i + x = simple i + simple j := by
      by_contra w
      have g := P.strict (P.add_root (P.root i) r.1 u)
        (P.add_root (P.root i) (P.root j) e) w
      rw [P.symm,map_add P.B,AddMonoidHom.add_apply,h,map_add,P.base,u] at g
      omega
    exact Or.inl ⟨e,add_left_cancel b,add_left_cancel (m.symm.trans (b.trans (add_comm _ _)))⟩
  rw [map_add,P.symm (simple j) (simple i),e,zero_add] at h
  refine Or.inr ⟨e,_,r.lower o h,(add_sub_cancel _ _).symm,?_,?_,?_⟩
  · rw [←add_sub_assoc,m,add_sub_cancel_left]
  · rw [map_sub,P.base,h]; decide
  rw [map_sub,e,u,sub_zero]

end Form

end QIso.Supplement.SimplyLaced
