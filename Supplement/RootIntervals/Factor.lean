import Supplement.RootIntervals.Segment

/-!
# Factoring a segment and detecting its first term

Transport a root and all later roots back towards one end.
Disjointness at the simple root then separates the entire
root subgroup from the tail that follows it.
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

theorem collect_segment (i : Bool) {a b : ℕ} (l : a < b) (r : b ≤ 6)
    {x : G} (h : x ∈ C.segment i a b) :
    ∃ y ∈ C.segment i (a+1) b, ∃ z ∈ C.root i a, y*z = x := by
  have m : C.root i a ≤ (C.segment i (a+1) b).normalizer := by
    intro g e
    have n : C.segment i (a+1) b ≤ (C.segment i (a+1) b).comap (MulAut.conj g).toMonoidHom := by
      apply C.segment_le
      intro k u v t p
      have q := commutator_le.mp ((R.internal i u (v.trans_le r)).trans
        (C.segment_mono i le_rfl v.le)) g e t p
      have s := (C.segment i (a+1) b).mul_mem q (C.member u v p)
      rw [commutatorElement_def,inv_mul_cancel_right] at s
      exact s
    exact mem_normalizer_fintype (fun _ t => n t)
  change x ∈ (↑(C.segment i a b) : Set G) at h
  rw [C.cons i l,coe_mul_of_right_le_normalizer_left _ _ m] at h
  exact Set.mem_mul.mp h

omit R [Finite G] in
theorem turn_le (i : Bool) {a b : ℕ} {J : Subgroup G}
    (h : ∀ j, a ≤ j → j < b → move (C.turn i) (C.root i j) ≤ J) :
    move (C.turn i) (C.segment i a b) ≤ J := by
  change (C.segment i a b).map (MulAut.conj (C.turn i)).toMonoidHom ≤ J
  unfold Coroots.segment
  simp only [Subgroup.map_iSup]
  exact iSup_le fun j => iSup_le fun m => h j m.1 m.2

theorem shorter (i : Bool) (j : ℕ) :
    move (C.turn i) (C.tail i (j+1)) ≤ C.tail (!i) j := by
  apply turn_le
  intro k l r
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [R.undo]
  exact C.in_tail (by omega) (by omega)

variable [Finite F] [Finite K]

theorem unique (i : Bool) (j : ℕ) {x : G}
    (m : x ∈ C.root i j) (h : x ∈ C.tail i (j+1)) : x = 1 := by
  induction j generalizing i x with
  | zero => exact R.first_unique (ringChar F) i h m
  | succ j ih =>
    have k := move_intro (C.turn i) m
    rw [R.undo] at k
    have e := ih (!i) k (R.shorter i (j+1) (move_intro _ h))
    exact (MulAut.conj (C.turn i)).injective (e.trans (map_one _).symm)

theorem omit_first (i : Bool) {a b : ℕ} (l : a < b) (r : b ≤ 6) {x : G}
    (m : x ∈ C.segment i a b) (h : x ∈ C.tail i (a+1)) : x ∈ C.segment i (a+1) b := by
  obtain ⟨y,u,z,v,e⟩ := R.collect_segment i l r m
  rw [←e] at h
  have t := R.unique i a v (((C.tail i (a+1)).mul_mem_cancel_left (C.within i r u)).mp h)
  rwa [←e,t,mul_one]

end Relations

end QIso.Supplement.Hexagon
