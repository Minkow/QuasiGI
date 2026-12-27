import Supplement.Chamber.Bound

/-!
# Eliminating both field degrees in the order estimate

For split root fields the two possible interchanges cost a
factor four. In the cubic case the larger degree is three times
the smaller, but neither interchange is possible.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open Equiv Multiplicative
universe w

theorem field_width {p n : ℕ} (h : 2 ≤ p) : 2 * n ≤ p^n := by
  apply le_trans _ (Nat.pow_le_pow_left h n)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    by_cases s : n = 0
    · subst n
      decide
    omega

theorem square_width {p n q : ℕ} (b : 2 ≤ p) (e : q = p^n) : 4 * (n*n) ≤ q^2 := by
  have h := Nat.pow_le_pow_left ((field_width (n := n) b).trans_eq e.symm) 2
  rwa [mul_pow,sq n,show 2^2 = 4 from rfl] at h

namespace Gallery
variable [Algebra F K] {L : Edge F K} {C : Coroots L G}
  [Finite G] [Finite F] [Finite K] (D : Gallery C)
include D

theorem split_order (size : 2 < Nat.card K) (e : Nat.card K = Nat.card F) :
    Nat.card (MulAut G) ≤ Nat.card F^16 := by
  obtain ⟨p,hp⟩ := CharP.exists F
  obtain ⟨n,_,r⟩ := Recognition.field_power (K := F) p
  have h := D.estimate size p (e.trans r) r
  rw [if_pos e,e,←sq,←pow_mul] at h
  apply h.trans
  rw [show 16=2*7+2 from rfl,pow_add]
  exact Nat.mul_le_mul_left _ (square_width (CharP.char_is_prime F p).two_le r)

theorem split_large (size : 2 < Nat.card K) (e : Nat.card K = Nat.card F)
    (s : 2^26 < Nat.card (MulAut G)) : 4 ≤ Nat.card F := by
  have h := s.trans_le (D.split_order size e)
  by_contra! m
  exact (show 3^16 ≤ 2^26 by decide).not_gt
    (h.trans_le (Nat.pow_le_pow_left (by omega : Nat.card F ≤ 3) 16))

theorem cubic_order (size : 2 < Nat.card K) (e : Nat.card K = Nat.card F^3) :
    Nat.card (MulAut G) ≤ Nat.card F^30 := by
  obtain ⟨p,hp⟩ := CharP.exists F
  obtain ⟨n,_,r⟩ := Recognition.field_power (K := F) p
  have t : Nat.card F < Nat.card K := by
    rw [e]
    exact lt_self_pow₀ (Finite.one_lt_card_iff_nontrivial.mpr inferInstance) (by decide)
  have m : Nat.card K = p^(n*3) := by rw [pow_mul,←r,e]
  have h := D.estimate size p m r
  rw [if_neg t.ne',one_mul,e,←pow_succ,←pow_mul] at h
  apply h.trans
  rw [show 30=(3+1)*7+2 from rfl,pow_add]
  apply Nat.mul_le_mul_left
  rw [mul_comm n 3,mul_assoc]
  exact (Nat.mul_le_mul_right _ (by decide : 3 ≤ 4)).trans
    (square_width (CharP.char_is_prime F p).two_le r)

end Gallery

end QIso.Supplement.Hexagon
