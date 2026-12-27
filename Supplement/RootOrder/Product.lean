import Supplement.RootOrder.Bound

/-!
# An injection at each cut of the positive sequence

Counting is in the opposite direction from the collection
argument. We use separation in a p-subgroup and do not yet
have permission to reorder two root elements.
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

def combine (i : Bool) {j : ℕ} (u : j < 6) :
    C.tail i (j+1) × C.root i j → C.tail i j :=
  fun p => ⟨p.1.val*p.2.val,(C.tail i j).mul_mem
    (C.decreasing i (Nat.le_succ _) p.1.property) (C.in_tail le_rfl u p.2.property)⟩

def weight (i : Bool) : ℕ → ℕ
  | 0 => 1
  | j+1 => Nat.card (C.root i j) * weight i j

theorem weight_pos [Finite G] (i : Bool) (a : ℕ) : 0 < C.weight i a := by
  induction a with
  | zero => exact Nat.one_pos
  | succ a ih => exact Nat.mul_pos Nat.card_pos ih

theorem successive (i : Bool) (j : ℕ) :
    Nat.card (C.root i j) * Nat.card (C.root i (j+1)) = Nat.card K * Nat.card F := by
  cases i
  · have h := C.root_pair (j+1)
    rw [C.next true j,C.next true (j+1),move_card,move_card] at h
    exact h
  exact C.root_pair j

theorem even_weight (i : Bool) (m : ℕ) : C.weight i (2*m) = (Nat.card K * Nat.card F)^m := by
  induction m with
  | zero => simp [weight]
  | succ m ih =>
    rw [Nat.mul_succ,weight,weight,←mul_assoc,mul_comm (Nat.card (C.root i (2*m+1))),
      C.successive,ih,pow_succ']

def size_at (i : Bool) (j : ℕ) := Nat.card (C.tail i j) * C.weight i j

end Coroots

namespace PositiveOrder
variable (P : PositiveOrder C) [Finite G] [Finite K] [Finite F]
include P

theorem inject (i : Bool) {j : ℕ} (u : j < 6) : Function.Injective (C.combine i u) := by
  rintro ⟨x,y⟩ ⟨w,t⟩ e
  have z : x.val * y.val = w.val * t.val := congrArg Subtype.val e
  have r : w.val⁻¹ * x.val = t.val * y.val⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul,←mul_assoc,←z,mul_inv_cancel_right]
  have a := P.separate i j
    ((C.tail i (j+1)).mul_mem ((C.tail i (j+1)).inv_mem w.property) x.property)
    (by rw [r]; exact (C.root i j).mul_mem t.property ((C.root i j).inv_mem y.property))
  have l := inv_mul_eq_one.mp a
  rw [l] at z
  exact Prod.ext (Subtype.ext l.symm) (Subtype.ext (mul_left_cancel z))

theorem lower (i : Bool) {j : ℕ} (u : j < 6) :
    Nat.card (C.tail i (j+1)) * Nat.card (C.root i j) ≤ Nat.card (C.tail i j) := by
  rw [←Nat.card_prod]
  exact Nat.card_le_card_of_injective _ (P.inject i u)

end PositiveOrder

end QIso.Supplement.Hexagon
