import Supplement.LongCycle.Bound
import Supplement.LongCycle.Even

/-!
# The normalizer of the long cycle has odd order

The unique fixed point, if present, is fixed by every
normalizing element. A normalizing involution would have
at most one more fixed point, contradicting parity.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X] {H : Subgroup G}
variable [Finite X] [FaithfulSMul G X] [Finite G]
variable (s : Nat.card X ≤ 24) (c : Nat.card H = 23)
include s c

theorem odd (d : EvenAction G X) : ¬ 2 ∣ Nat.card H.normalizer := by
  intro w
  obtain ⟨a,l⟩ := exists_prime_orderOf_dvd_card' (G := H.normalizer) 2 w
  have h : orderOf a.val = 2 := (Subgroup.orderOf_coe a).trans l
  have u := fixed_bound X c a.property (fun _ t j => no_commuting s c h t j)
  have m := remaining s c
  rw [Nat.card_coe_set_eq] at m
  have f : Fix H X ⊆ Function.fixedPoints (toPermHom G X a.val) := by
    intro x k
    exact (Set.ncard_le_one (Set.toFinite _)).mp (by omega : (Fix H X).ncard ≤ 1)
      _ (keeps k a.property) _ k
  have v := d a.val h
  unfold Nat.ModEq at v
  rw [Nat.card_coe_set_eq] at v
  have y := Set.ncard_diff_add_ncard_of_subset f
  omega

theorem odd_bound (d : EvenAction G X) : Nat.card H.normalizer ∣ 253 := by
  have q := normalizer23 (toPermHom G X) (faithful_action G X) s c
  have k := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (odd s c d)
  exact k.symm.dvd_of_dvd_mul_left q

end QIso.Supplement.Witt
