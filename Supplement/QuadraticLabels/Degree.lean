import Supplement.QuadraticLabels.Growth
import Supplement.Paired.Degree

/-!
# A degree of q⁹ from four commutator pairs and two free pairs

The commutator pairs account for q⁴. The detecting line and
the four free parameters give q⁵. The two arguments use the
same line and need no independence between the two images.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.QuadraticLabels
open Amplification Index Multiplicative
universe v t u w
variable {I : Type u} {F A G : Type v} [Field F] [AddCommGroup A] [Group G]
  {ι : Multiplicative A →* G} {Z : Type t} [CommGroup Z]
  {χ ψ : Multiplicative A →* Z}

open Fusion

namespace Frame
variable (D : Frame I ι F) [Finite I] [Finite F] [CharP F 2] [Finite A] [Module (ZMod 2) A]
  {B : Type w} [Finite B] [Finite G]

theorem model (P : Directions B F G) (h : P.Independent) {m : ℕ}
    (n : 2*m ≤ Nat.card B) (e : ∀ a, ι (lift D.L a) = P.line a)
    (c : ∀ i t b, Commute (P.x i t) (ι b)) :
    Model G (Nat.card F ^ (m + 1 + 2*Nat.card I)) := by
  have w := P.weight h n e c
  have b : ι (lift D.L (ofAdd 1)) ≠ 1 := by
    rw [e]
    exact P.nontrivial
  rw [pow_add,pow_succ]
  exact Amplification.field 2 b w (fun a => D.growth a)

theorem nine (P : Directions B F G) (h : P.Independent)
    (n : 8 ≤ Nat.card B) (l : 2 ≤ Nat.card I)
    (e : ∀ a, ι (lift D.L a) = P.line a)
    (c : ∀ i t b, Commute (P.x i t) (ι b)) :
    Model G (Nat.card F ^ 9) := by
  exact (D.model P h (m := 4) n e c).mono (Nat.pow_le_pow_right Nat.card_pos (by omega))

theorem degree (P : Directions B F G) (h : P.Independent)
    (n : 8 ≤ Nat.card B) (l : 2 ≤ Nat.card I)
    (e : ∀ a, ι (lift D.L a) = P.line a)
    (c : ∀ i t b, Commute (P.x i t) (ι b)) {X : Type*} [Finite X]
    (ρ : G →* Equiv.Perm X) (i : Function.Injective ρ) : Nat.card F ^ 9 ≤ Nat.card X :=
  (D.nine P h n l e c).degree ρ i

theorem power (P : Directions B F G) (h : P.Independent)
    (n : 8 ≤ Nat.card B) (l : 2 ≤ Nat.card I)
    (e : ∀ a, ι (lift D.L a) = P.line a)
    (c : ∀ i t b, Commute (P.x i t) (ι b)) {a : ℕ} (s : a ≤ Nat.card F ^ 90) :
    Power G a :=
  power_of_labels (D.nine P h n l e c) Nat.card_pos (e := 9) (by decide) (by decide)
    (Nat.pow_le_pow_left Finite.one_lt_card _) (by decide) s

end Frame

end QIso.Supplement.QuadraticLabels
