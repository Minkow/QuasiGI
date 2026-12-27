import Supplement.WittAction.Congruence

/-!
# The primes eleven and twenty-three occur once

Every subgroup of order seven has three nontrivial orbits.
Its normalizer therefore has order prime to twenty-three.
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

omit [Finite X] [FaithfulSMul G X] in
theorem one_eleven (P : Sylow 11 G) : Nat.card P = 11 :=
  once P ((by decide : 11 ∣ 10200960).trans D.lower)
    (fun h => (by decide : ¬11^2 ∣ 244823040) (h.trans D.divides))

omit [Finite X] [FaithfulSMul G X] in
theorem one_large (P : Sylow 23 G) : Nat.card P = 23 :=
  once P ((by decide : 23 ∣ 10200960).trans D.lower)
    (fun h => (by decide : ¬23^2 ∣ 244823040) (h.trans D.divides))

theorem prime_to_large (P : Sylow 7 K) (a : 7 ∣ Nat.card K) :
    ¬ 23 ∣ Nat.card P.toSubgroup.normalizer := by
  have c := once P a (fun h => (by decide : ¬7^2 ∣ 244823040)
    ((h.trans K.card_subgroup_dvd_card).trans D.divides))
  have s := D.seven ((card_map_of_injective K.subtype_injective).trans c)
  rw [←fix_image] at s
  obtain ⟨k,_,u,w⟩ := divisor X c
  have b := D.size
  rw [show k = 3 by omega] at w
  intro h
  rcases show Nat.card (Fix P.toSubgroup X) = 2 ∨
      Nat.card (Fix P.toSubgroup X) = 3 by omega with f|f
  · rw [f] at w
    exact (by decide : ¬23 ∣ 6 * (2 * 7^3 * 6)) (h.trans w)
  rw [f] at w
  exact (by decide : ¬23 ∣ 6 * (6 * 7^3 * 6)) (h.trans w)

end Action

end QIso.Supplement.Witt
