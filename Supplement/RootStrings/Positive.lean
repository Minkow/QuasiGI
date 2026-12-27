import Supplement.RootStrings.Step
import Supplement.HexagonDegree.Model

/-!
# Opposition from commutator relations

Each of three pairs of steps removes exactly one factor of
each field size. Collection gives the matching upper bound.
Thus the opposite intersection has one element. This is the
last condition needed for the positive subgroup.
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
variable (R : Relations C) [Finite G] [Finite K] [Finite F]
include R

theorem distance {n : ℕ} (h : 2*n ≤ 6) : Nat.card (C.tail true 0) =
    Nat.card (overlap C true (2*n)) * (Nat.card K * Nat.card F)^n := by
  induction n with
  | zero => simp [overlap]
  | succ n ih =>
    rw [Nat.mul_succ] at h ⊢
    have a := R.step false (by omega : 2*n < 6)
    have b := R.step true (by omega : 2*n+1 < 6)
    simp [Coroots.pos_size] at a b
    rw [ih (by omega),a,b,pow_succ',mul_assoc (Nat.card (overlap C true (2*n+2))),mul_assoc]

theorem opposite : C.tail true 0 ⊓ move C.longest (C.tail true 0) = ⊥ := by
  have h := R.distance (by decide : 2*3 ≤ 6)
  have k := R.upper
  rw [h] at k
  have a : Nat.card (overlap C true (2*3)) ≤ 1 :=
    Nat.le_of_mul_le_mul_right (k.trans_eq (one_mul _).symm)
      (pow_pos (Nat.mul_pos Nat.card_pos Nat.card_pos) _)
  exact card_eq_one.mp (Nat.le_antisymm a Nat.card_pos)

theorem cardinal : Nat.card (C.tail true 0) = (Nat.card K * Nat.card F)^3 := by
  have h := R.distance (by decide : 2*3 ≤ 6)
  have k : overlap C true (2*3) = ⊥ := R.opposite
  rwa [k,card_bot,one_mul] at h

def gallery : Gallery C where
  U := C.tail true 0
  torus := C.tail_torus _ _
  scales₁ := R.scales₁
  scales₂ := R.scales₂
  braid := R.braid
  disjoint := R.opposite
  ascent := R.ascent
  strip := R.strip

theorem covered (s : 2 < Nat.card K) : Covered G :=
  ⟨K,F,_,_,inferInstance,inferInstance,inferInstance,L,C,s,⟨R.gallery⟩⟩

theorem model (s : 2 < Nat.card K) (a : RootData K F G) : RootModel G :=
  ⟨K,F,_,_,inferInstance,inferInstance,inferInstance,L,C,s,⟨R.gallery⟩,a⟩

end Relations

end QIso.Supplement.Hexagon
