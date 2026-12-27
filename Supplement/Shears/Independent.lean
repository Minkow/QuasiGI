import Supplement.Shears.Degree

/-!
# Two independently scaled lines

If a first character kills the second axis, the two families
are disjoint. Otherwise a single change of the second scalar
gives two disjoint copies of the first family. No simultaneous
choice of a basis of eigenvectors is required.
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
variable (D E : Direction ι F V) {ρ : G →* Perm X}

def fixes : Prop := ∀ a t z, D.move a t (E.axis z) = E.axis z

theorem constant (h : D.fixes E) (χ : Observed ι ρ Z) (p : Fˣ × V) :
    (D.transport χ p.1 p.2).val.comp E.line = χ.val.comp E.line := by
  apply MonoidHom.ext
  intro z
  change D.pull χ.val p.1 p.2 (Multiplicative.ofAdd (E.axis z.toAdd)) = _
  rw [eval,h _ _ _]
  rfl

theorem moved (χ : Observed ι ρ Z) (h : χ.val.comp D.line ≠ 1)
    {a : Fˣ} (n : a ≠ 1) (t : V) :
    (D.transport χ a t).val.comp D.line ≠ χ.val.comp D.line := by
  intro e
  apply n
  apply Units.ext
  apply Index.separates (D.add χ.val) ((D.active χ.val).mp h)
  intro z
  rw [←D.changed χ.val a t,Units.val_one,one_mul]
  exact DFunLike.congr_fun e (Multiplicative.ofAdd z)

theorem two_families [Finite A] [Finite Z] [Finite F] [Finite V]
    (χ ψ : Observed ι ρ Z) (c : χ.val.comp D.line ≠ 1) (d : ψ.val.comp E.line ≠ 1)
    (h : ∀ p q : Fˣ × V, D.transport χ p.1 p.2 ≠ E.transport ψ q.1 q.2) :
    2 * ((Nat.card F - 1) * Nat.card V) ≤ Nat.card (Observed ι ρ Z) := by
  letI : Finite (Multiplicative A →* Z) := Index.finiteHom
  let f : (Fˣ × V) ⊕ (Fˣ × V) → Observed ι ρ Z :=
    Sum.elim (fun p => D.transport χ p.1 p.2) (fun q => E.transport ψ q.1 q.2)
  rw [←Nat.card_units,←Nat.card_prod,two_mul,←Nat.card_sum]
  apply Nat.card_le_card_of_injective f
  rintro (p|p) (q|q) eq
  · exact congrArg Sum.inl (D.distinguish c (congrArg Subtype.val eq))
  · exact False.elim (h p q eq)
  · exact False.elim (h q p eq.symm)
  exact congrArg Sum.inr (E.distinguish d (congrArg Subtype.val eq))

variable [Finite A] [Finite F] [Finite V]

theorem doubled [Finite Z] (s : 2 < Nat.card F) (p : D.fixes E) (r : E.fixes D)
    (t : V) (χ ψ : Observed ι ρ Z) (c : χ.val.comp D.line ≠ 1)
    (d : ψ.val.comp E.line ≠ 1) :
    2 * ((Nat.card F - 1) * Nat.card V) ≤ Nat.card (Observed ι ρ Z) := by
  by_cases k : χ.val.comp E.line = 1
  · apply D.two_families E χ ψ c d
    intro u v e
    have l := D.constant E p χ u
    rw [e,k] at l
    exact E.survives d v.1 v.2 l
  have l : ∃ a : Fˣ, a ≠ 1 := by
    by_contra! e
    letI : Subsingleton Fˣ := ⟨fun a b => (e a).trans (e b).symm⟩
    have y := Nat.card_of_subsingleton (1 : Fˣ)
    rw [Nat.card_units] at y
    omega
  obtain ⟨a,n⟩ := l
  have b : (E.transport χ a t).val.comp D.line ≠ 1 := by
    rw [E.constant D r χ (a,t)]
    exact c
  apply D.two_families D χ (E.transport χ a t) c b
  intro u v e
  have i := D.constant E p χ u
  rw [e,D.constant E p (E.transport χ a t) v] at i
  exact E.moved χ k n t i

theorem joint [Finite X] [Module F A] (s : 2 < Nat.card F) (p : D.fixes E) (r : E.fixes D)
    (t : V) (i : Function.Injective ρ) :
    2 * ((Nat.card F - 1) * Nat.card V) ≤ Nat.card X := by
  let q := ringChar F
  letI : Fact q.Prime := ⟨CharP.char_is_prime F q⟩
  letI := SmallIndex.prime q F A
  letI := action ι ρ
  obtain ⟨χ,c⟩ := D.detects ρ q i
  obtain ⟨ψ,d⟩ := E.detects ρ q i
  exact (D.doubled E s p r t χ ψ c d).trans (Index.support_bound _ X (prime q))

end Direction

end QIso.Supplement.Shears
