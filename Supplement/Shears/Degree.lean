import Supplement.Shears.Transport

/-!
# A permutation degree bound with no missing scalar

The (q−1)|V| distinct labels are all nontrivial on the same
line. The fraction bound recovers the full q|V|, including
the binary case.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Shears
open Equiv Subgroup MulAction Index
universe v w u t

variable {G F A V : Type v} [Group G] [Field F] [AddCommGroup A]
  {ι : Multiplicative A →* G}
  {X : Type w} (ρ : G →* Perm X) {Z : Type t} [CommGroup Z]

namespace Direction
variable (D : Direction ι F V)

theorem labels [Finite A] [Finite Z] {ρ : G →* Perm X}
    (χ : Observed ι ρ Z) (h : χ.val.comp D.line ≠ 1) :
    letI := action ι ρ
    Nat.card (Fˣ × V) ≤ Nat.card (Visible D.line X Z) := by
  letI : Finite (Multiplicative A →* Z) := Index.finiteHom
  letI := action ι ρ
  let f : Fˣ × V → Visible D.line X Z := fun p =>
    ⟨D.transport χ p.1 p.2,D.survives h _ _⟩
  apply Nat.card_le_card_of_injective f
  intro a b e
  exact D.distinguish h (congrArg (fun v : Visible D.line X Z => v.val.val) e)

include D in
theorem degree [Module F A] [Finite F] [Finite A] [Finite V] [Finite X] (i : Function.Injective ρ) :
    Nat.card F * Nat.card V ≤ Nat.card X := by
  let p := ringChar F
  letI : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  letI := SmallIndex.prime p F A
  letI := action ι ρ
  obtain ⟨χ,h⟩ := D.detects ρ p i
  have k := (Nat.mul_le_mul_left _ (D.labels χ h)).trans (visible_bound (prime p) D.line X)
  rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative F ≃ F),Nat.card_prod,
    ←Nat.card_units,mul_left_comm] at k
  exact Nat.le_of_mul_le_mul_left k Nat.card_pos

end Direction

end QIso.Supplement.Shears
