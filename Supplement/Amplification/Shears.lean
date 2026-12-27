import Supplement.Amplification.Model
import Supplement.Amplification.Directions

/-!
# Using independent shears together with the pairing

The case of a field line uses restriction of scalars only for
separating a point from a stabilizer. The moves on the extra
coordinates need only preserve the additive group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Supplement
open Subgroup Index MulAction Shears
universe u v w t s
variable {G : Type v} [Group G] {C R : Subgroup G} {X : Type w}
  {Z : Type t} [CommGroup Z]

open Multiplicative Amplification

variable {A F V : Type v} [AddCommGroup A] [Field F] {ι : Multiplicative A →* G}
  {j : Multiplicative F →* Multiplicative A} {r k : ℕ}

theorem Amplification.field [Finite A] [Finite F] (p : ℕ) [Fact p.Prime]
    [Module (ZMod p) A]
    (n : ι (j (ofAdd 1)) ≠ 1) (h : Weight ι j r)
    (g : ∀ {Z : Type} [CommGroup Z] [Finite Z], PrimeLine Z →
      Growth ι j Z ((Nat.card F - 1) * k)) :
    Model G (r * Nat.card F * k) := by
  refine ⟨A,Multiplicative F,inferInstance,inferInstance,inferInstance,inferInstance,
    p,inferInstance,inferInstance,ι,j,ofAdd 1,r,k,n,?_,h,?_,?_⟩
  · exact Finite.one_lt_card
  · rw [Nat.card_congr (toAdd : Multiplicative F ≃ F)]
    exact g (prime p)
  rw [Nat.card_congr (toAdd : Multiplicative F ≃ F)]

namespace Shears.Direction
variable (D : Direction ι F V)

theorem growth [Finite A] [Finite F] [Finite V] [Finite Z] :
    Growth ι D.line Z ((Nat.card F - 1) * Nat.card V) := by
  intro χ h
  rw [←Nat.card_units,←Nat.card_prod]
  exact encode (fun p : Fˣ × V => D.pull χ p.1 p.2) (D.distinguish h)
    (fun _ => D.reach _ _ _) (fun _ => D.survives h _ _)

theorem amplified [Finite A] [Finite F] [Finite V] [Module F A] (w : Weight ι D.line r) :
    Model G (r * Nat.card F * Nat.card V) := by
  let p := ringChar F
  letI : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  letI := SmallIndex.prime p F A
  exact Amplification.field p (j := D.line) D.nonzero w (fun _ => D.growth)

theorem paired {I : Type u} [Finite I] [Finite G] [Finite F] [Finite A] [Finite V]
    [Module F A] (P : Fusion.Directions I F G) (h : P.Independent) {m : ℕ}
    (n : 2*m ≤ Nat.card I) (e : ∀ a, ι (D.line a) = P.line a)
    (c : ∀ i t b, Commute (P.x i t) (ι b)) :
    Model G (Nat.card F ^ m * Nat.card F * Nat.card V) :=
  D.amplified (P.weight h n e c)

end Shears.Direction

end QIso.Supplement
