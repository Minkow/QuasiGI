import Supplement.WittAction.Primes

/-!
# The two ambient normalizers

The long cycle gives order 253 in either degree. For the
prime eleven there are one or two fixed points, and the
normalizer is transitive on them.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

namespace Action
variable (D : Action G X)
include D
variable [Finite G] [Finite X] [FaithfulSMul G X]
variable {K : Subgroup G}

omit [FaithfulSMul G X] in
theorem fixed_factor [IsPretransitive K X] (P : Sylow 11 K) (c : Nat.card P = 11) :
    11*(Nat.card X-22) ∣ Nat.card P.toSubgroup.normalizer := by
  have t := D.eleven ((card_map_of_injective K.subtype_injective).trans c)
  rw [←fix_image] at t
  have k := D.size
  have u := fixed_index P X (Set.nonempty_coe_sort.mp
    (Nat.card_pos_iff.mp (by omega : 0 < Nat.card (Fix P.toSubgroup X))).1)
  rwa [c,t,mul_comm] at u

theorem norm_eleven (P : Sylow 11 G) :
    Nat.card P.toSubgroup.normalizer = 11*(Nat.card X-22)*5 := by
  haveI := D.transitive
  have c := D.one_eleven P
  have t := D.eleven c
  have k := D.size
  have d := fixed_index P X (Set.nonempty_coe_sort.mp
    (Nat.card_pos_iff.mp (by omega : 0 < Nat.card (Fix P.toSubgroup X))).1)
  rw [c,t,mul_comm] at d
  obtain ⟨z,_,u,w⟩ := divisor X c
  rw [t,show z=2 by omega] at w
  apply order_eleven (by omega) (by omega) d _ _ (residue P)
  · have v := Nat.dvd_gcd w P.toSubgroup.normalizer.card_subgroup_dvd_card
    rcases D.sizes with ⟨e,h⟩|⟨e,h⟩ <;> rw [e,h] at v <;> rw [e] <;> exact v
  rw [P.toSubgroup.normalizer.index_mul_card]
  rcases D.sizes with ⟨e,h⟩|⟨e,h⟩ <;> rw [e,h] <;> decide

theorem norm_large (P : Sylow 23 G) : Nat.card P.toSubgroup.normalizer = 253 := by
  have c := D.one_large P
  obtain ⟨k,p,t,w⟩ := divisor X c
  have b := D.size
  rw [show k=1 by omega,Nat.factorial_eq_one.mpr
    (by omega : Nat.card (Fix P.toSubgroup X) ≤ 1)] at w
  have l : Nat.card P.toSubgroup.normalizer ≤ 506 := Nat.le_of_dvd (by decide) w
  have a := card_dvd_of_le P.toSubgroup.le_normalizer
  rw [c] at a
  obtain ⟨u,e⟩ := a
  have j := P.toSubgroup.normalizer.index_mul_card
  rw [e] at j
  rcases D.sizes with ⟨_,h⟩|⟨_,h⟩
  · have r := quotient_residue (n := 443520) (by decide) (by decide) (j.trans h) (residue P)
    unfold Nat.ModEq at r
    omega
  have r := quotient_residue (n := 10644480) (by decide) (by decide) (j.trans h) (residue P)
  unfold Nat.ModEq at r
  omega

end Action

end QIso.Supplement.Witt
