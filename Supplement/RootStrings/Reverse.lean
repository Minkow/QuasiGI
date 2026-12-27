import Supplement.RootStrings.Sequence

/-!
# Reversing the root sequence

The braid relation modulo the torus identifies the two last
chambers. Squaring a simple reflection acts trivially on each
root subgroup, so the identification propagates along the
whole sequence.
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
namespace Reflections
variable (S : Reflections C) [Finite G]
include S

theorem reverse_word (i : Bool) : move (C.word i 6) (C.pos i) = C.neg i := by
  rw [←C.opposite]
  cases i
  · have e := move_iff.mpr (C.pos_torus false S.braid)
    rw [move_mul] at e
    have h := congrArg (move (C.word false 6)) e
    rw [←move_mul,mul_inv_cancel,move_one] at h
    exact h.symm
  rfl

theorem undo (i : Bool) (j : ℕ) : move (C.turn i) (C.root i (j+1)) = C.root (!i) j := by
  rw [C.next,←move_mul]
  exact move_iff.mpr (C.root_torus (!i) j (S.square i))

theorem last (i : Bool) : C.root (!i) 5 = C.pos i := by
  have e : move (C.turn i) (C.root (!i) 5) = move (C.turn i) (C.pos i) := by
    rw [C.swap,←S.reverse_word i]
    simp only [Coroots.root,Coroots.word,move_mul,move_one,Bool.not_not]
  simpa only [move_inv] using congrArg (move (C.turn i)⁻¹) e

theorem reverse (i : Bool) {j : ℕ} (h : j < 6) :
    C.root i j = C.root (!i) (5-j) := by
  induction j generalizing i with
  | zero => exact (S.last i).symm
  | succ j ih =>
    have e := ih (!i) (by omega)
    rw [Bool.not_not,show 5-j=5-(j+1)+1 by omega] at e
    rw [C.next,e,S.undo]

theorem same (i : Bool) : C.tail i 0 ≤ C.tail (!i) 0 := by
  apply C.tail_le
  intro j _ h
  rw [S.reverse i h]
  exact C.in_tail (Nat.zero_le _) (by omega)

theorem positive (i : Bool) : C.tail i 0 = C.tail true 0 := by
  cases i
  · exact le_antisymm (S.same false) (S.same true)
  rfl

theorem stable (i : Bool) : C.turn i ∈ (C.tail i 1).normalizer := by
  apply mem_normalizer_fintype
  have h : move (C.turn i) (C.tail i 1) ≤ C.tail i 1 := by
    change (C.tail i 1).map (MulAut.conj (C.turn i)).toMonoidHom ≤ _
    unfold Coroots.tail
    simp only [Subgroup.map_iSup]
    refine iSup_le fun j => iSup_le fun m => ?_
    change move (C.turn i) (C.root i j) ≤ C.tail i 1
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [S.undo,S.reverse (!i) (by omega : k < 6),Bool.not_not]
    exact C.in_tail (by omega) (by omega)
  exact fun _ m => h (move_intro _ m)

theorem along (i : Bool) (a j : ℕ) (h : a+j < 6) :
    C.root (!i) a ≤ move (C.word i j) (C.tail true 0) := by
  induction j generalizing i a with
  | zero =>
    rw [C.empty,move_one,←S.positive (!i)]
    exact C.in_tail (Nat.zero_le _) (by omega)
  | succ j ih =>
    rw [C.step,move_mul,←S.undo i a]
    apply move_le
    simpa only [Bool.not_not] using ih (!i) (a+1) (by omega)

theorem ascent (i : Bool) (j : ℕ) (h : j < 6) :
    C.pos i ≤ move (C.word (!i) j) (C.tail true 0) := by
  simpa using S.along (!i) 0 j (by omega)

end Reflections

end QIso.Supplement.Hexagon
