import Supplement.RootIntervals.Reflection

/-!
# Confining the commutator to the middle group

The second reflection interchanges the two arguments. Its
action on the surviving interval removes the fourth root as
well. This works from either end of the sequence.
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
namespace Relations
variable (R : Relations C) [Finite G]
include R
variable [Finite K] [Finite F]

theorem narrow (i : Bool) (h : CommuteSubgroups (C.root i 0) (C.root i 2)) :
    ⁅C.root i 0,C.root i 4⁆ ≤ C.segment i 2 4 := by
  apply commutator_le.mpr
  intro x a y b
  by_cases k : x = 1
  · simp [k,commutatorElement_def]
  apply R.omit_first i (by decide : 1 < 4) (by decide)
    (commutator_le.mp (R.internal i (by decide : 0 < 4) (by decide)) x a y b)
  obtain ⟨t,m,e⟩ := C.torus_unit i a k
  let w := (MulAut.conj t)⁻¹ y
  have p : w ∈ C.root i 4 := by
    have n := move_intro t⁻¹ b
    rw [move_iff.mpr (C.root_torus i 4 (C.t.range.inv_mem m))] at n
    rw [show w = MulAut.conj t⁻¹ y by rw [map_inv]]
    exact n
  have z := R.reflected i h p
  have v : MulAut.conj t ⁅C.unitRoot i,w⁆ ∈ C.tail i 2 := by
    have n := move_intro t z
    rw [move_iff.mpr (C.tail_torus i 2 m)] at n
    exact n
  rwa [map_commutatorElement,e,show MulAut.conj t w = y from MulAut.apply_inv_self _ _ _] at v

omit [Finite K] [Finite F] in
theorem switch (i : Bool) :
    move (C.turn (!i)) ⁅C.root i 0,C.root i 4⁆ = ⁅C.root i 0,C.root i 4⁆ := by
  rw [show move (C.turn (!i)) ⁅C.root i 0,C.root i 4⁆ =
    ⁅move (C.turn (!i)) (C.root i 0),move (C.turn (!i)) (C.root i 4)⁆ from
    map_commutator _ _ (MulAut.conj _).toMonoidHom,
    R.right_turn i (by decide : 0 < 5),R.right_turn i (by decide : 4 < 5),
    Subgroup.commutator_comm]

theorem middle (i : Bool) (h : CommuteSubgroups (C.root i 0) (C.root i 2)) :
    ⁅C.root i 0,C.root i 4⁆ ≤ C.root i 2 := by
  have k := R.narrow i h
  have t : move (C.turn (!i)) (C.segment i 2 4) ≤ C.segment i 1 3 := by
    change (C.segment i 2 4).map (MulAut.conj (C.turn (!i))).toMonoidHom ≤ _
    unfold Coroots.segment
    simp only [Subgroup.map_iSup]
    refine iSup_le fun j => iSup_le fun m => ?_
    change move (C.turn (!i)) (C.root i j) ≤ C.segment i 1 3
    rw [R.right_turn i (by omega : j < 5)]
    exact C.member (by omega) (by omega)
  have n := (move_le (C.turn (!i)) k).trans t
  rw [R.switch] at n
  intro x m
  have l := R.omit_first i (by decide : 1 < 3) (by decide) (n m)
    (C.within i (by decide : 4 ≤ 6) (k m))
  rwa [C.single] at l

end Relations

end QIso.Supplement.Hexagon
