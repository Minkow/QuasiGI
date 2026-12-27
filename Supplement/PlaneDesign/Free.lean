import Supplement.LongCycle.Bound

/-!
# A stable subset with no fixed point

For a prime-order permutation, any such subset has cardinality
divisible by the prime.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X] [Finite X]

theorem stable_dvd {p : ℕ} [Fact p.Prime] {g : G} (h : orderOf g = p)
    (A : Set X) (s : ∀ ⦃x⦄, x ∈ A → g • x ∈ A) (f : ∀ ⦃x⦄, x ∈ A → g • x ≠ x) :
    p ∣ A.ncard := by
  have i : zpowers g ≤ stabilizer G A :=
    zpowers_le.mpr ((mem_stabilizer_set' (Set.toFinite _)).mpr s)
  let Y : SubMulAction (zpowers g) X :=
    { carrier := A
      smul_mem' := fun a _ h => (mem_stabilizer_set' (Set.toFinite _)).mp (i a.property) h }
  have m : Nat.card (fixedPoints (zpowers g) Y) = 0 := by
    apply Nat.card_eq_zero.mpr
    left
    exact ⟨fun y => f y.val.property
      (congrArg Subtype.val (y.property ⟨g,mem_zpowers g⟩))⟩
  have c := (IsPGroup.of_card (p := p) (n := 1)
    (by rw [pow_one,Nat.card_zpowers,h] : Nat.card (zpowers g) = _)).card_modEq_card_fixedPoints Y
  change Nat.card Y ≡ Nat.card (fixedPoints (zpowers g) Y) [MOD p] at c
  rw [m] at c
  rw [←Nat.card_coe_set_eq]
  exact Nat.dvd_of_mod_eq_zero c

end QIso.Supplement.Witt
