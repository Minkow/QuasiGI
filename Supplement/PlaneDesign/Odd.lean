import Supplement.PlaneDesign.Parity
import Supplement.PlaneAction.Action

/-!
# Odd normalizers at seven and eleven

An involution in either normalizer cannot centralize a nontrivial
prime element. It then fixes at most one letter in each regular
orbit. This leaves at most four fixed letters, so parity would
force exactly two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X] {S : Octads X 0}
variable [Finite X]

namespace Preserves
variable (d : Preserves G S)
include d
variable {p : ℕ} [Fact p.Prime] {H : Subgroup G} [FaithfulSMul G X]

theorem odd_normalizer (v : EvenAction G X) (c : Nat.card H = p)
    (l : 7 ≤ p) (u : Nat.card (Fix H X) ≤ 1) [Finite G] :
    ¬2 ∣ Nat.card H.normalizer := by
  intro m
  obtain ⟨a,b⟩ := exists_prime_orderOf_dvd_card' (G := H.normalizer) 2 m
  have h := (Subgroup.orderOf_coe a).trans b
  have s : Nat.card X = 22 := S.size
  have j := fixed_bound X c a.property
    (no_centralizer v (by omega) (by omega) c u h a.property)
  have r := (Nat.mul_le_mul_left _ l).trans j
  have e := v a.val h
  unfold Nat.ModEq at e
  have y := Set.ncard_diff_add_ncard_of_subset (fixes_singleton u a.property)
  rw [Nat.card_coe_set_eq] at u e
  apply d.not_two h
  rw [Nat.card_coe_set_eq]
  omega

theorem plane_fixed [Finite G] (t : IsMultiplyPretransitive G X 3)
    (h : Nat.card H = p) (l : ¬p ∣ 96) : Nat.card (Fix H X) = 22 % p := by
  refine fixed_of_triples S.size (by decide) ?_ h l
  intro U b
  obtain ⟨m,e,_⟩ := d.multiple t b
  exact dvd_of_mul_left_eq m e

end Preserves

end QIso.Supplement.Witt
