import Supplement.PlaneAction.Action

/-!
# Two normalizers in degree twenty-two

The order of the eleven-normalizer is 55, and the order of
the seven-normalizer is 21. Neither involves the other prime.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

namespace Plane
variable (D : Plane G X)
include D
variable [Finite X]
variable [Finite G] [FaithfulSMul G X]

omit [Finite X] [FaithfulSMul G X] in
theorem c7 (P : Sylow 7 G) : Nat.card P = 7 :=
  once P (by rw [D.order]; decide) (by rw [D.order]; decide)

omit [Finite X] [FaithfulSMul G X] in
theorem c11 (P : Sylow 11 G) : Nat.card P = 11 :=
  once P (by rw [D.order]; decide) (by rw [D.order]; decide)

theorem n7 (P : Sylow 7 G) : Nat.card P.toSubgroup.normalizer = 21 := by
  have a := D.c7 P
  have b : Nat.card (Fix P.toSubgroup X) = 1 := D.fixed a (by decide)
  obtain ⟨k,_,h,t⟩ := divisor X a
  rw [D.size,b] at h
  rw [b,show k=3 by omega] at t
  have m := Nat.dvd_gcd t P.toSubgroup.normalizer.card_subgroup_dvd_card
  rw [D.order] at m
  have e := card_dvd_of_le P.toSubgroup.le_normalizer
  rw [a] at e
  obtain ⟨u,v⟩ := e
  have r := P.toSubgroup.normalizer.index_mul_card
  rw [v,D.order] at r
  rw [v] at m
  have p := quotient_residue (n := 63360) (by decide) (by decide) r (residue P)
  obtain ⟨w,z⟩ : u ∣ 36 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 7) m
  have y := p.mul_right w
  rw [←z] at y
  have l : 5 ≤ w := by unfold Nat.ModEq at y; omega
  have j := Nat.mul_le_mul_left u l
  rw [←z] at j
  unfold Nat.ModEq at p
  omega

theorem n11 (P : Sylow 11 G) : Nat.card P.toSubgroup.normalizer = 55 := by
  have a := D.c11 P
  have b : Nat.card (Fix P.toSubgroup X) = 0 := D.fixed a (by decide)
  obtain ⟨k,_,h,t⟩ := divisor X a
  rw [D.size,b] at h
  rw [b,show k=2 by omega] at t
  have m := Nat.dvd_gcd t P.toSubgroup.normalizer.card_subgroup_dvd_card
  rw [D.order] at m
  have e := card_dvd_of_le P.toSubgroup.le_normalizer
  rw [a] at e
  exact order_eleven (u := 1) (by decide) (by decide) e m
    (by rw [P.toSubgroup.normalizer.index_mul_card,D.order]; decide) (residue P)

end Plane

end QIso.Supplement.Witt
