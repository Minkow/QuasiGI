import Supplement.Lattice.Count

/-!
# Roots meeting a fixed root at inner product one

Two such roots interact only if they sum to the fixed root.
Given a third direction, one of it and its partner is orthogonal
to a specified member of the pair.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SimplyLaced
open Finset
universe u v
variable {I : Type u}

namespace Form
variable (P : Form I)

variable [Fintype I] {x y z : Vector I}

theorem partner (e : P.Root z) (m : x ∈ P.near z) : z-x ∈ P.near z := by
  obtain ⟨r,h⟩ := P.mem_near.mp m
  refine P.mem_near.mpr ⟨P.subtract e r h,?_⟩
  rw [map_sub,show P.B z z = 2 from e,h]
  decide

theorem paired (m : x ∈ P.near z) (e : x+y = z) : P.B x y = -1 := by
  obtain ⟨r,h⟩ := P.mem_near.mp m
  rw [←e,map_add P.B,AddMonoidHom.add_apply,show P.B x x = 2 from r,P.symm y x] at h
  omega

theorem apart (e : P.Root z) (m : x ∈ P.near z) (n : y ∈ P.near z)
    (b : x+y ≠ z) : 0 ≤ P.B x y := by
  have k : z-x ≠ y := fun f => b (by rw [←f,add_sub_cancel])
  have h := P.strict (P.mem_near.mp (P.partner e m)).1 (P.mem_near.mp n).1 k
  rw [map_sub P.B,AddMonoidHom.sub_apply,(P.mem_near.mp n).2] at h
  omega

theorem transversal (e : P.Root z) (m : y ∈ P.near z) (h : 3 ≤ (P.near z).card) :
    ∃ d ∈ P.near z, P.B y d = 0 := by
  have t : ¬P.near z ⊆ ({y,z-y} : Finset (Vector I)) := by
    intro k
    have f := card_le_card k
    have g := card_insert_le y ({z-y} : Finset (Vector I))
    rw [card_singleton] at g
    omega
  obtain ⟨d,u,b⟩ := not_subset.mp t
  rw [mem_insert,mem_singleton,not_or] at b
  have p : y+d ≠ z := fun f => b.2 (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans f))
  have a := P.apart e m u p
  have l := P.strict (P.mem_near.mp m).1 (P.mem_near.mp u).1 (Ne.symm b.1)
  by_cases f : P.B y d = 0
  · exact ⟨d,u,f⟩
  refine ⟨z-d,P.partner e u,?_⟩
  rw [map_sub,P.symm y z,(P.mem_near.mp m).2]
  omega

end Form

end QIso.Supplement.SimplyLaced
