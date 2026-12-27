import Supplement.RootStrings.Reverse

/-!
# Collecting roots with open-interval commutators

Only the order from the first simple root to the second is
specified. Reversal gives the same normalization for every
tail in either order.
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

def Coroots.between (C : Coroots L G) (j k : ℕ) : Subgroup G :=
  ⨆ l, ⨆ (_ : j < l ∧ l < k), C.root true l

structure Relations (C : Coroots L G) : Prop extends Reflections C where
  interval : ∀ j k, j < k → k < 6 → ⁅C.root true j,C.root true k⁆ ≤ C.between j k

namespace Relations
variable (R : Relations C) [Finite G]
include R

theorem later (i : Bool) {j k : ℕ} (u : j < k) (h : k < 6) :
    ⁅C.root i j,C.root i k⁆ ≤ C.tail i (j+1) := by
  cases i
  · rw [R.reverse false (u.trans h),R.reverse false h,Bool.not_false,Subgroup.commutator_comm]
    apply (R.interval _ _ (by omega : 5-k < 5-j) (by omega)).trans
    apply iSup_le
    intro l
    apply iSup_le
    intro m
    rw [R.reverse true (by omega : l < 6)]
    exact C.in_tail (by omega) (by omega)
  apply (R.interval _ _ u h).trans
  exact iSup_le fun _ => iSup_le fun m => C.in_tail m.1 (m.2.trans h)

theorem normalizes (i : Bool) (j : ℕ) : C.root i j ≤ (C.tail i (j+1)).normalizer := by
  intro g b
  have a : C.tail i (j+1) ≤ (C.tail i (j+1)).comap (MulAut.conj g).toMonoidHom := by
    apply C.tail_le
    intro k l h x m
    have t := commutator_le.mp (R.later i l h) g b x m
    have d := (C.tail i (j+1)).mul_mem t (C.in_tail l h m)
    rw [commutatorElement_def,inv_mul_cancel_right] at d
    exact d
  exact mem_normalizer_fintype (fun _ q => a q)

theorem collect (i : Bool) {j : ℕ} (h : j < 6) {x : G} (m : x ∈ C.tail i j) :
    ∃ y ∈ C.tail i (j+1), ∃ z ∈ C.root i j, y*z = x := by
  change x ∈ (↑(C.tail i j) : Set G) at m
  rw [C.peel i h,coe_mul_of_right_le_normalizer_left _ _ (R.normalizes i j)] at m
  exact Set.mem_mul.mp m

theorem strip (i : Bool) (x : G) (h : x ∈ C.tail true 0) :
    ∃ v ∈ C.tail true 0, ∃ z ∈ C.pos i, v*z = x ∧ MulAut.conj (C.turn i) v ∈ C.tail true 0 := by
  rw [←R.positive i] at h ⊢
  obtain ⟨v,m,z,p,e⟩ := R.collect i (by decide : 0 < 6) h
  have d := C.decreasing i (by decide : 0 ≤ 1)
  have t := move_intro (C.turn i) m
  rw [move_iff.mpr (R.stable i)] at t
  exact ⟨v,d m,z,p,e,d t⟩

end Relations

end QIso.Supplement.Hexagon
