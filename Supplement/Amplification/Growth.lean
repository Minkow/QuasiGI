import Supplement.Amplification.Motion
import Supplement.Shears.Restricted

/-!
# Distinct conjugate labels that still see one line

The growth condition concerns finite homomorphism sets alone. It
quantifies over no permutation actions of the ambient group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Supplement
open Subgroup Index MulAction Shears
universe u v w t s
variable {G : Type v} [Group G] {C R : Subgroup G} {X : Type w}
  {Z : Type t} [CommGroup Z]

namespace Amplification
open Equiv
variable {A : Type u} [Group A] {J : Type s} [Group J] {ι : A →* G} {j : J →* A}
  {k : ℕ}

abbrev Detected (ι : A →* G) (j : J →* A) (χ : A →* Z) :=
  {ψ : A →* Z // Reach ι χ ψ ∧ ψ.comp j ≠ 1}

def Growth (ι : A →* G) (j : J →* A) (Z : Type t) [CommGroup Z] (k : ℕ) : Prop :=
  ∀ χ : A →* Z, χ.comp j ≠ 1 → k ≤ Nat.card (Detected ι j χ)

variable [Finite A] [Finite Z]
attribute [local instance] Index.finiteHom

theorem encode {L : Type w} {χ : A →* Z} (f : L → A →* Z)
    (i : Function.Injective f) (t : ∀ l, Reach ι χ (f l)) (n : ∀ l, (f l).comp j ≠ 1) :
    Nat.card L ≤ Nat.card (Detected ι j χ) :=
  Nat.card_le_card_of_injective (fun l => (⟨f l,t l,n l⟩ : Detected ι j χ))
    (fun _ _ h => i (congrArg Subtype.val h))

theorem Growth.map {U : Type w} [Group U] (h : Growth ι j Z k) (π : G →* U) :
    Growth (π.comp ι) j Z k := by
  intro χ n
  apply (h χ n).trans
  let f (y : Detected ι j χ) : Detected (π.comp ι) j χ :=
    ⟨y.val,y.property.1.map π,y.property.2⟩
  exact Nat.card_le_card_of_injective f (fun _ _ e => Subtype.ext
    (congrArg (fun x : Detected (π.comp ι) j χ => x.val) e))

theorem Growth.labels (h : Growth ι j Z k) {ρ : G →* Perm X} {χ : A →* Z}
    (t : Observes ι ρ χ) (n : χ.comp j ≠ 1) :
    letI := MulAction.compHom X (ρ.comp ι)
    k ≤ Nat.card (Visible j X Z) := by
  letI := MulAction.compHom X (ρ.comp ι)
  apply (h χ n).trans
  let f (y : Detected ι j χ) : Visible j X Z :=
    ⟨⟨y.val,y.property.1.support t⟩,y.property.2⟩
  exact Nat.card_le_card_of_injective f
    (fun _ _ e => Subtype.ext (congrArg (fun v : Visible j X Z => v.val.val) e))

end Amplification

end QIso.Supplement
