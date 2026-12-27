import Supplement.Chamber.Outer

/-!
# The automorphism bound with both root-field degrees

The scalar factors cancel against the common torus. The two
possible interchanges contribute at most four, and contribute
nothing when the two fields have different orders.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup MulAction
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
variable [Algebra F K] {L : Edge F K} {C : Coroots L G}

namespace Gallery
variable (D : Gallery C) [Finite G]

variable [Finite F] [Finite K]

theorem orientation_index (size : 2 < Nat.card K) : Nat.card D.both ≤
    (if Nat.card K = Nat.card F then 4 else 1) * Nat.card D.oriented := by
  split
  · exact D.count_signs size
  next h =>
    rw [D.different size h,one_mul]
    exact (Nat.card_congr (Subgroup.topEquiv : (⊤ : Subgroup D.both) ≃* D.both).toEquiv).symm.le

omit [Finite G] [Finite F] [Finite K] in
theorem degree_of_power {E : Type v} [Field E] [Finite E] {p e : ℕ}
    [hp : Fact p.Prime] [Algebra (ZMod p) E] (h : Nat.card E = p^e) :
    Module.finrank (ZMod p) E = e := by
  apply Nat.pow_right_injective hp.out.two_le
  have b := Module.natCard_eq_pow_finrank (K := ZMod p) (V := E)
  rwa [Nat.card_eq_fintype_card (α := ZMod p),ZMod.card,h,eq_comm] at b

include D
theorem aut_bound (size : 2 < Nat.card K) (p : ℕ) [CharP F p] {m n : ℕ}
    (e : Nat.card K = p^m) (r : Nat.card F = p^n) :
    Nat.card (MulAut G) ≤ Nat.card G *
      ((if Nat.card K = Nat.card F then 4 else 1) * (m*n)) := by
  letI : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  letI := extend_char F K p
  letI := ZMod.algebra K p
  letI := ZMod.algebra F p
  apply D.aut_size
  have t := D.oriented_bound p
  rw [degree_of_power e,degree_of_power r] at t
  exact ((D.orientation_index size).trans (Nat.mul_le_mul_left _ t)).trans
    (le_of_eq (by rw [mul_left_comm]))

theorem estimate (size : 2 < Nat.card K) (p : ℕ) [CharP F p] {m n : ℕ}
    (e : Nat.card K = p^m) (r : Nat.card F = p^n) :
    Nat.card (MulAut G) ≤ (Nat.card K * Nat.card F)^7 *
      ((if Nat.card K = Nat.card F then 4 else 1) * (m*n)) :=
  (D.aut_bound size p e r).trans (Nat.mul_le_mul_right _ D.order)

end Gallery

end QIso.Supplement.Hexagon
