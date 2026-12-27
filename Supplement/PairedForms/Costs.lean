import Supplement.PairedForms.Frobenius

/-!
# The costs of the nondegenerate pairings

Seven independent pairs suffice above the binary field.
Ten suffice over every finite field. The field labels are
faithful as soon as one point on a fused line survives.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PairedForms
open Multiplicative Fusion
universe v u w t
variable {G F : Type v} [Group G] [Field F] {I : Type u} {J : Type w}
  {L : Multiplicative F →* G}

structure Transitive (L : Multiplicative F →* G) : Prop where
  nonzero : L (ofAdd 1) ≠ 1
  varies : ∀ a : F, a ≠ 0 → ∃ g, g * L (ofAdd 1) = L (ofAdd a) * g

theorem Transitive.injective (r : Transitive L) : Function.Injective L := by
  apply (injective_iff_map_eq_one _).mpr
  intro x h
  by_contra n
  obtain ⟨g,e⟩ := r.varies x.toAdd (fun t => n (toAdd.injective t))
  change g * L (ofAdd 1) = L x * g at e
  rw [h,one_mul] at e
  exact r.nonzero (mul_left_cancel (e.trans (mul_one g).symm))

namespace Pairs
variable (D : Pairs I L) [Finite I] [Finite F] [Finite G]
include D

theorem line (r : Transitive L) {s : ℕ} (l : s ≤ Nat.card I) :
    Line G (Nat.card F^(s+1)) := by
  apply (D.directions r.injective).bound (D.independent _) _ r.varies
  rw [Nat.card_sum,←two_mul]
  exact Nat.mul_le_mul_left _ l

theorem seven (r : Transitive L) (l : 7 ≤ Nat.card I) (q : 3 ≤ Nat.card F)
    {n : ℕ} (p : n ≤ Nat.card F ^ 88) : Power G n :=
  power_of_field (D.line r l) Nat.card_pos (e := 10) (by decide) (by decide)
    (le_trans (by decide : 2^10 ≤ 3^8) (Nat.pow_le_pow_left q _)) (by decide) p

theorem ten (r : Transitive L) (l : 10 ≤ Nat.card I)
    {n : ℕ} (p : n ≤ Nat.card F ^ 132) : Power G n :=
  power_of_field (D.line r l) Nat.card_pos (e := 11) (by decide) (by decide)
    (Nat.pow_le_pow_left Finite.one_lt_card _) (by decide) p

end Pairs

end QIso.Supplement.PairedForms
