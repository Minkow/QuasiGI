import Supplement.WittGeneration.Inside

/-!
# The common cofactor for the two transitive actions

After removing the degree and the two forced divisors the
cofactor is 5760 in both cases. Two Sylow congruences force
the index to be one.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

theorem small_index {j : ℕ} (v : j ∣ 5760) (a : j ≡ 1 [MOD 23])
    (b : j ≡ 1 [MOD 11] ∨ j ≡ 5 [MOD 11]) : j = 1 := by
  obtain ⟨t,e⟩ := v
  have c := a.mul_right t
  rw [←e,one_mul] at c
  have l : 194 ≤ t := by
    rcases b with h|h
    · have m := h.mul_right t
      rw [←e,one_mul] at m
      unfold Nat.ModEq at c m
      omega
    have m := h.mul_right t
    rw [←e] at m
    unfold Nat.ModEq at c m
    omega
  have k := Nat.mul_le_mul_left j l
  rw [←e] at k
  unfold Nat.ModEq at a b
  omega

namespace Action
variable (D : Action G X)
include D
variable [Finite G] [Finite X] [FaithfulSMul G X]
variable {K : Subgroup G}
variable (a : 7 ∣ Nat.card K) (b : 23 ∣ Nat.card K)
include a b
variable [IsPretransitive K X]

theorem cofactor : K.index ∣ 5760 := by
  obtain ⟨x⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card X by have := D.size; omega)).1
  have m := (stabilizer K x).index_dvd_card
  rw [index_stabilizer_of_transitive] at m
  obtain ⟨t,e⟩ := Nat.lcm_dvd m (Nat.lcm_dvd a (D.has_large a b))
  have j := K.index_mul_card
  rw [e,mul_left_comm] at j
  refine ⟨t,?_⟩
  rcases D.sizes with ⟨s,u⟩|⟨s,u⟩
  · rw [s,u,show Nat.lcm 23 (Nat.lcm 7 253) = 1771 by decide] at j
    omega
  rw [s,u,show Nat.lcm 24 (Nat.lcm 7 253) = 42504 by decide] at j
  omega

theorem full : K = ⊤ :=
  Subgroup.index_eq_one.mp (small_index (D.cofactor a b) (D.large_residue a b)
    (D.eleven_residue a b))

end Action

end QIso.Supplement.Witt
