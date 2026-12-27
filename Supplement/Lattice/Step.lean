import Supplement.Lattice.Reflection

/-!
# Walking down a path in the diagram

At a consecutive pair only the two indicated reflections need move
the current root. The orthogonality conditions concern disjoint
parts of the list, allowing the path to end at a branch vertex.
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

def Step (l : List I) (i j : I) : Prop :=
  ∃ s t, l = s ++ i :: j :: t ∧ P.B (simple i) (simple j) = -1 ∧
    (∀ k ∈ t, P.B (simple k) (simple i) = 0) ∧
    (∀ k ∈ s, P.B (simple k) (simple j) = 0)

theorem reflect_zero {i : I} {x : Vector I} (h : P.B (simple i) x = 0) :
    P.reflect i x = x := by rw [reflect_def,h,zero_smul,sub_zero]

theorem word_zero {l : List I} {x : Vector I} (h : ∀ k ∈ l, P.B (simple k) x = 0) :
    P.word l x = x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [word_cons,ih (fun _ hy => h _ (List.mem_cons_of_mem _ hy)),
      P.reflect_zero (h i List.mem_cons_self)]

theorem reflect_edge {i j : I} (h : P.B (simple i) (simple j) = -1) :
    P.reflect i (simple j) = simple j + simple i := by
  rw [reflect_def,h,neg_one_smul,sub_neg_eq_add]

@[simp] theorem reflect_self (i : I) : P.reflect i (simple i) = -simple i := by
  rw [reflect_def,P.base]
  norm_num [two_smul]

theorem advance {l : List I} {i j : I} (h : P.Step l i j) :
    P.word l (simple i) = simple j := by
  obtain ⟨s,t,rfl,e,f,g⟩ := h
  have b := (P.symm (simple j) (simple i)).trans e
  rw [word_append,word_cons,word_cons,P.word_zero f,P.reflect_edge b,map_add,
    reflect_self,P.reflect_edge e,add_comm (simple j) (simple i),neg_add_cancel_left,
    P.word_zero g]

theorem walk {l : List I} {i j : I} {L : AddSubgroup (Vector I)}
    (stable : ∀ x ∈ L, P.word l x ∈ L)
    (m : simple i ∈ L) (p : Relation.ReflTransGen (P.Step l) i j) : simple j ∈ L := by
  induction p with
  | refl => exact m
  | tail _ e ih => exact (P.advance e) ▸ stable _ ih

theorem reflect_mem {L : AddSubgroup (Vector I)} {i : I} {x : Vector I}
    (hi : simple i ∈ L) (h : x ∈ L) : P.reflect i x ∈ L :=
  L.sub_mem h (L.zsmul_mem hi _)

theorem peel {L : AddSubgroup (Vector I)} {s : List I}
    (hs : ∀ i ∈ s, simple i ∈ L) {x : Vector I} (h : P.word s x ∈ L) : x ∈ L := by
  induction s with
  | nil => exact h
  | cons i s ih =>
    rw [word_cons] at h
    have z := P.reflect_mem (hs i List.mem_cons_self) h
    rw [reflect_twice] at z
    exact ih (fun j hj => hs j (List.mem_cons_of_mem _ hj)) z

end Form

end QIso.Supplement.SimplyLaced
