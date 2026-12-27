import Supplement.RootStrings.Intervals
import Supplement.RootStrings.Separation

/-!
# The order of the collected product

The open-interval law gives an upper bound before uniqueness of
the factors has been proved. Every tail is a p-group in the
defining characteristic.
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

namespace Coroots
variable (C : Coroots L G)

theorem root_pair (j : ℕ) :
    Nat.card (C.root true j) * Nat.card (C.root true (j+1)) = Nat.card K * Nat.card F := by
  induction j with
  | zero => rw [C.next,move_card,C.first,C.first,C.pos_size,C.pos_size]; rfl
  | succ j ih =>
    rw [C.next true (j+1),move_card,C.next (!true) j,move_card,Bool.not_not,mul_comm]
    exact ih

variable [Finite K] [Finite F]

theorem pos_power (p : ℕ) [CharP F p] (i : Bool) : IsPGroup p (C.pos i) := by
  letI := Gallery.extend_char F K p
  cases i
  · obtain ⟨_,_,r⟩ := Recognition.field_power (K := F) p
    exact IsPGroup.of_card ((C.pos_size false).trans r)
  obtain ⟨_,_,r⟩ := Recognition.field_power (K := K) p
  exact IsPGroup.of_card ((C.pos_size true).trans r)

theorem root_power (p : ℕ) [CharP F p] (i : Bool) (j : ℕ) : IsPGroup p (C.root i j) := by
  induction j generalizing i with
  | zero => exact C.pos_power p i
  | succ j ih => exact (ih (!i)).map (MulAut.conj (C.turn i)).toMonoidHom

theorem separates (p : ℕ) [CharP F p] (i : Bool) {H : Subgroup G}
    (h : IsPGroup p H) (b : C.neg i ≤ H) : C.pos i ⊓ H = ⊥ := by
  letI := Gallery.extend_char F K p
  cases i
  · exact C.right.separate p h b
  exact C.left.separate p h b

end Coroots

namespace Relations
variable (R : Relations C) [Finite G]
include R

theorem step_count (i : Bool) {j : ℕ} (h : j < 6) :
    Nat.card (C.tail i j) ≤ Nat.card (C.tail i (j+1)) * Nat.card (C.root i j) := by
  let f : C.tail i (j+1) × C.root i j → C.tail i j := fun p =>
    ⟨p.1.val*p.2.val,(C.tail i j).mul_mem (C.decreasing i (Nat.le_succ j) p.1.property)
      (C.in_tail le_rfl h p.2.property)⟩
  rw [←Nat.card_prod]
  apply Nat.card_le_card_of_surjective f
  rintro ⟨x,b⟩
  obtain ⟨y,m,z,n,e⟩ := R.collect i h b
  exact ⟨(⟨y,m⟩,⟨z,n⟩),Subtype.ext e⟩

theorem count {n : ℕ} (h : 2*n ≤ 6) :
    Nat.card (C.tail true 0) ≤ Nat.card (C.tail true (2*n)) * (Nat.card K * Nat.card F)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ] at h ⊢
    apply (ih (by omega)).trans
    rw [pow_succ',←mul_assoc]
    apply Nat.mul_le_mul_right
    apply (R.step_count true (by omega : 2*n < 6)).trans
    apply (Nat.mul_le_mul_right _ (R.step_count true (by omega : 2*n+1 < 6))).trans
    rw [mul_assoc,mul_comm (Nat.card (C.root true (2*n+1))),C.root_pair]

theorem upper : Nat.card (C.tail true 0) ≤ (Nat.card K * Nat.card F)^3 := by
  have y := R.count (by decide : 2*3 ≤ 6)
  rwa [show 2*3 = 6 from rfl,C.empty_tail,card_bot,one_mul] at y

theorem power [Finite K] [Finite F] (p : ℕ) [CharP F p] (i : Bool) (j : ℕ)
    (h : j ≤ 6) : IsPGroup p (C.tail i j) := by
  by_cases m : j < 6
  · rw [C.peel i m]
    exact (power p i (j+1) m).to_sup_of_normal_left' (C.root_power p i j) (R.normalizes i j)
  rw [show j = 6 by omega,C.empty_tail]
  exact IsPGroup.of_card (n := 0) (by rw [card_bot,pow_zero])
termination_by 6-j

end Relations

end QIso.Supplement.Hexagon
