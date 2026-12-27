import Supplement.Lattice.Step

/-!
# Integral cyclicity at a fork

The two remaining arms have lengths one and two. After the stem
has been recovered, removing its reflections leaves the operator T
on these arms. Its third power separates the one-vertex arm over
the integers. No division by two or by three is needed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SimplyLaced
open Finset
universe u v
variable {I : Type u}

structure Fork (P : Form I) where
  stem : List I
  start : I
  hub : I
  b : I
  c : I
  d : I
  distinct : (stem ++ [b,c,d]).Nodup
  all : ∀ i, i ∈ stem ++ [b,c,d]
  branch : hub ∈ stem
  path : ∀ i ∈ stem, Relation.ReflTransGen (P.Step (stem ++ [b,c,d])) start i
  ba : P.B (simple b) (simple hub) = -1
  ca : P.B (simple c) (simple hub) = -1
  da : P.B (simple d) (simple hub) = 0
  bc : P.B (simple b) (simple c) = 0
  bd : P.B (simple b) (simple d) = 0
  cd : P.B (simple c) (simple d) = -1

namespace Fork
variable {P : Form I} (F : Fork P)
abbrev order := F.stem ++ [F.b,F.c,F.d]
def T := P.word [F.b,F.c,F.d]

theorem hub_image :
    F.T (simple F.hub) = simple F.hub + simple F.b + simple F.c := by
  rw [T,Form.word_cons,Form.word_cons,Form.word_cons,Form.word_nil,
    P.reflect_zero F.da,P.reflect_edge F.ca,map_add,P.reflect_edge F.ba,
    P.reflect_zero F.bc]

theorem b_image : F.T (simple F.b) = -simple F.b := by
  rw [T,Form.word_cons,Form.word_cons,Form.word_cons,Form.word_nil,
    P.reflect_zero ((P.symm _ _).trans F.bd),P.reflect_zero ((P.symm _ _).trans F.bc),
    P.reflect_self]

theorem c_image : F.T (simple F.c) = simple F.d := by
  rw [T,Form.word_cons,Form.word_cons,Form.word_cons,Form.word_nil,
    P.reflect_edge ((P.symm _ _).trans F.cd),map_add,P.reflect_self,P.reflect_edge F.cd,
    add_comm (simple F.d) (simple F.c),neg_add_cancel_left,P.reflect_zero F.bd]

theorem d_image : F.T (simple F.d) = -(simple F.c + simple F.d) := by
  rw [T,Form.word_cons,Form.word_cons,Form.word_cons,Form.word_nil,
    P.reflect_self,map_neg,P.reflect_edge F.cd,map_neg,map_add,
    P.reflect_zero F.bd,P.reflect_zero F.bc,add_comm]

theorem third : F.T (F.T (F.T (simple F.hub))) = simple F.hub + simple F.b := by
  simp only [F.hub_image,map_add,F.b_image,F.c_image,map_neg,F.d_image]
  abel

/-- Integral generation by a single simple root and its forward images. -/
theorem cyclic {L : AddSubgroup (Vector I)}
    (stable : ∀ x ∈ L, P.word F.order x ∈ L) (start : simple F.start ∈ L) :
    ∀ i, simple i ∈ L := by
  have m : ∀ i ∈ F.stem, simple i ∈ L := fun i h => P.walk stable start (F.path i h)
  have t : ∀ x ∈ L, F.T x ∈ L := by
    intro x hx
    have z := stable x hx
    rw [order,Form.word_append] at z
    exact P.peel m z
  have a := m _ F.branch
  have ab := t _ (t _ (t _ a))
  rw [F.third] at ab
  have b : simple F.b ∈ L := by simpa using L.sub_mem ab a
  have p := t _ a
  rw [F.hub_image] at p
  have c : simple F.c ∈ L := by simpa using L.sub_mem p ab
  have d : simple F.d ∈ L := F.c_image ▸ t _ c
  intro i
  have hi := F.all i
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with h|rfl|rfl|rfl
  · exact m _ h
  · exact b
  · exact c
  · exact d

end Fork

end QIso.Supplement.SimplyLaced
