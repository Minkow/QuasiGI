import Supplement.SmallRank.Product
import Supplement.SmallRank.Split

/-!
# Intrinsic order estimates on two pairs and over small fields

A pair of generators suffices for the joint order comparison
through dimension six. The fallback with three generators is
needed only over fields of size at most nine.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LowPolar
open Module Submodule Polar Isometry
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V]
open Subgroup Overlap
variable {O : Model K V} {n : ℕ}
  {T : Type v} [Group T]

variable [Finite T] [IsSimpleGroup T]

omit [Finite T] [IsSimpleGroup T] in
theorem triangular (e : T ≃* Projectivization (fullGroup O)) {d : ℕ}
    (h : finrank K V * (finrank K V + 1) ≤ d * 2) : Nat.card T ≤ Nat.card K ^ d := by
  apply le_of_not_gt
  intro z
  have r := Nat.pow_lt_pow_left z (by decide : 2 ≠ 0)
  rw [←pow_mul] at r
  exact r.not_ge ((PolarIndex.order e).trans (Nat.pow_le_pow_right Nat.card_pos h))

omit [Finite T] [IsSimpleGroup T] in
theorem tiny_field (m : finrank K V ≤ 6) (e : T ≃* Projectivization (fullGroup O))
    (s : Nat.card K ≤ 4) : Nat.card T ≤ 2^42 := by
  have b := triangular (d := 21) e ((Nat.mul_le_mul m (Nat.succ_le_succ m)).trans (by decide))
  exact b.trans ((Nat.pow_le_pow_left s _).trans (by decide))

omit [Finite T] in
theorem absorb (t : T) : (32*Threshold.height t)^34 ≤ Threshold.height t ^ 40 := by
  have l : 2^40 ≤ Threshold.height t := le_max_left _ _
  rw [mul_pow,show 40 = 6+34 from rfl,pow_add]
  exact Nat.mul_le_mul_right _ ((by decide : 32^34 ≤ (2^40)^6).trans (Nat.pow_le_pow_left l _))

theorem basic_order (A : Chart O 2) (large : 4 < Nat.card K)
    (e : T ≃* Projectivization (fullGroup O)) :
    ∃ t : T, Nat.card K * (Nat.card (fixedUnits O.s)+1) ≤ 32 * Threshold.height t := by
  obtain ⟨t,k⟩ := SmallRank.joint_order A large e
  have h : orderOf t ≤ Threshold.height t := le_trans (le_max_right _ _) (le_max_right _ _)
  have j : Nat.card (fixedUnits O.s)+1 ≤ 2 * Nat.card (fixedUnits O.s) := by
    have p : 0 < Nat.card (fixedUnits O.s) := Nat.card_pos
    omega
  refine ⟨t,(Nat.mul_le_mul (show Nat.card K ≤ Nat.card K + 1 by omega) j).trans ?_⟩
  rw [mul_left_comm]
  omega

theorem two_chart (A : Chart O 2) (e : T ≃* Projectivization (fullGroup O))
    (s : 4 < Nat.card K) {k : ℕ} (h : finrank K V * (finrank K V + 1) * k ≤ 102) :
    ∃ t : T, Nat.card T ^ k ≤ Threshold.height t ^ 40 := by
  have z : Nat.card T ^ k ≤ Nat.card K ^ 51 := by
    have u := Nat.pow_le_pow_left (PolarIndex.order e) k
    rw [←pow_mul,←pow_mul,mul_comm 2 k] at u
    by_contra! l
    have r := Nat.pow_lt_pow_left l (by decide : 2 ≠ 0)
    rw [←pow_mul,←pow_mul] at r
    exact r.not_ge (u.trans (Nat.pow_le_pow_right Nat.card_pos h))
  obtain ⟨t,l⟩ := basic_order A s e
  have r : Nat.card K ^ 3 ≤ (32 * Threshold.height t)^2 := by
    rw [show (3 : ℕ) = 2+1 from rfl,pow_succ]
    apply le_trans (Nat.mul_le_mul_left _ (field_square O.s))
    rw [←mul_pow]
    exact Nat.pow_le_pow_left l _
  refine ⟨t,z.trans (le_trans ?_ (absorb _))⟩
  rw [show (51 : ℕ) = 3*17 from rfl,pow_mul,show (34 : ℕ) = 2*17 from rfl,pow_mul]
  exact Nat.pow_le_pow_left r _

theorem small_fixed (hi : finrank K V ≤ 6)
    (s : 4 < Nat.card K) (r : Nat.card (fixedUnits O.s) ≤ 2)
    (e : T ≃* Projectivization (fullGroup O)) (na : Diagonal.Nonabelian T) :
    Threshold.Test T := by
  have j : Nat.card K ≤ 9 := (field_square O.s).trans
    ((Nat.pow_le_pow_left (Nat.succ_le_succ r) _).trans (by decide))
  rcases lt_or_ge 4 (finrank K V) with v|v
  · apply (SmallRank.three v s e).test (le_refl _)
    have t := (triangular (d := 21) e ((Nat.mul_le_mul hi (Nat.succ_le_succ hi)).trans
      (by decide))).trans (Nat.pow_le_pow_left j _)
    exact ⟨1,(Nat.pow_le_pow_left t _).trans ((by decide : (9^21)^3 ≤ (2^40)^40).trans
      (Nat.pow_le_pow_left (le_max_left _ _) _))⟩
  have t := triangular (d := 10) e ((Nat.mul_le_mul v (Nat.succ_le_succ v)).trans (by decide))
  exact SmallRank.small_test na (t.trans ((Nat.pow_le_pow_left j _).trans (by decide)))

end QIso.Supplement.LowPolar
