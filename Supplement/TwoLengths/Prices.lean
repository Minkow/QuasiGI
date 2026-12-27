import Supplement.TwoLengths.Coxeter

/-!
# Counting the two parameter fields separately

The same products control the unipotent order and the number
of positions. The short field contributes to twelve roots and
two simple pairs.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node
variable {F K G : Type v} [Field F] [Field K] [Group G]
namespace Data
variable {P : Frame F K G} (T : Data P)

variable [Finite F] [Finite K]

theorem product (h : Multipliers P) :
    (∏ x : Positive, Nat.card (T.U x.val)) ≤ Nat.card F ^ 12 * Nat.card K ^ 12 := by
  rw [←Fintype.prod_subtype_mul_prod_subtype (fun x : Positive => x.val.long)]
  have a (x : Long) : Nat.card (T.U x.val.val) = Nat.card F := by
    rw [T.size h,order,if_pos x.property]
  have b (x : Short) : Nat.card (T.U x.val.val) = Nat.card K := by
    rw [T.size h,order,if_neg x.property]
  simp only [a,b,Finset.prod_const,Finset.card_univ]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right Nat.card_pos
    (Nat.card_eq_fintype_card.ge.trans Long.bound))
    (Nat.pow_le_pow_right Nat.card_pos (Nat.card_eq_fintype_card.ge.trans Short.bound))

variable [Finite G] [IsSimpleGroup G] (p : ℕ) [CharP F p] [CharP K p] [Fact p.Prime]
include T

theorem sizes (h : Multipliers P) {k : ℕ} (e : Nat.card K = Nat.card F ^ k) :
    ∃ E : Panels.Chambers P p, E.Sizes (Nat.card F) (12+12*k) (2+2*k) := by
  obtain ⟨l,r⟩ := T.reverses
  refine ⟨_,(T.chart h).sizes A p r Node.card.le ?_ ?_⟩
  · apply (T.product h).trans_eq
    rw [e,←pow_mul,Nat.mul_comm k,←pow_add]
  rw [simple_product,e,←pow_mul,Nat.mul_comm k,←pow_add]

include p in
theorem covered (h : Multipliers P) : Panels.Covered G := by
  obtain ⟨l,r⟩ := T.reverses
  exact ((T.chart h).chambers A p r).covered_four Node.card.le

end Data

end QIso.Supplement.TwoLengths
