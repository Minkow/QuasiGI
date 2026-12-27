import Supplement.RootOrder.Normalizer
import Supplement.RootOrder.Cuts

/-!
# Conjugating successively toward an endpoint

The first root normalizes the following tail. After one
reflection a bracket in this tail belongs to a shorter
interval by induction. Repeat from the opposite end to
obtain both strict inequalities.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open MulAction

variable [Algebra F K] {L : Edge F K} {C : Coroots L G}
namespace PositiveOrder
variable (P : PositiveOrder C) [Finite G] [Finite K] [Finite F]
include P

theorem forward_bracket (i : Bool) {j k : ℕ} (l : j < k) (u : k < 6) :
    ⁅C.root i j,C.root i k⁆ ≤ C.tail i (j+1) := by
  induction j generalizing i k with
  | zero =>
    apply commutator_le.mpr
    intro x a y b
    have v := C.in_tail (i := i) (n := 1) l u b
    have r := move_intro x v
    rw [move_iff.mpr (P.normalizes i a)] at r
    exact (C.tail i 1).mul_mem r ((C.tail i 1).inv_mem v)
  | succ j ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have e : move (C.turn i) ⁅C.root i (j+1),C.root i (k+1)⁆ ≤ C.tail (!i) (j+1) := by
      rw [show move (C.turn i) ⁅C.root i (j+1),C.root i (k+1)⁆ =
        ⁅move (C.turn i) (C.root i (j+1)),move (C.turn i) (C.root i (k+1))⁆ from
        map_commutator _ _ (MulAut.conj _).toMonoidHom,P.undo,P.undo]
      exact ih (!i) (by omega) (by omega)
    have v : C.segment (!i) (j+1) 5 ≤ move (C.turn i) (C.tail i (j+1+1)) := by
      apply C.segment_le
      intro a s t
      rw [←P.undo i a]
      exact move_le _ (C.in_tail (by omega) (by omega))
    apply commutator_le.mpr
    intro x a y b
    have d := C.in_tail (i := i) (n := 1) (by omega : 1 ≤ j+1) (by omega) a
    have m := C.in_tail (i := i) (n := 1) (by omega : 1 ≤ k+1) u b
    have t := move_intro (C.turn i) (commutator_mem_commutator a b)
    have r := move_intro (C.turn i) ((C.tail i 1).commutator_le_self
      (commutator_mem_commutator d m))
    rw [move_iff.mpr (P.stable i)] at r
    have f : MulAut.conj (C.turn i) ⁅x,y⁆ ∈ C.tail (!!i) (6-5) := by
      rw [Bool.not_not]
      exact r
    obtain ⟨g,h,w⟩ := v (P.intersection (!i) (by omega : j+1 ≤ 5) (by decide) (e t) f)
    have q : g = ⁅x,y⁆ := (MulAut.conj (C.turn i)).injective w
    exact q ▸ h

theorem relations : Relations C where
  toReflections := P.toReflections
  interval j k l u := by
    have v := P.forward_bracket false (by omega : 5-k < 5-j) (by omega)
    rw [P.reverse false (by omega : 5-k < 6),P.reverse false (by omega : 5-j < 6),
      Bool.not_false,show 5-(5-k)=k by omega,show 5-(5-j)=j by omega,
      Subgroup.commutator_comm,show 5-k+1=6-k by omega] at v
    intro x m
    exact P.intersection true l u.le (P.forward_bracket true l u m) (v m)

end PositiveOrder

end QIso.Supplement.Hexagon
