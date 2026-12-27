import Supplement.Normalizer.Implementers

/-!
# Counting linear implementers from one cyclic vector

The permutation label and the image of a cyclic vector determine
the implementer even on a quotient in modular characteristic.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Deletion
open Implementer
universe v
variable {G V D I : Type v} [Group G] [AddCommGroup V] [Field D] [Module D V]
  [Fintype I] {F : Aug D I →ₗ[D] V} {ρ : G →* AddAut V}

theorem Model.cyclic (m : Model ρ F) :
    ∃ (a : G) (u : V), ∀ (f h : V ≃ₗ[D] V) (b : G),
      (∀ x, f (ρ a x) = ρ b (f x)) → (∀ x, h (ρ a x) = ρ b (h x)) →
      f u = h u → f = h := by
  obtain ⟨a,u,h⟩ := cyclic_quotient (le_trans (by decide) m.letters) m.onto m.even
  exact ⟨a,u,fun f k _ => h.ext f k⟩

theorem Model.linear_count [Finite G] [Finite V] (m : Model ρ F) :
    Nat.card (Implementer.Linear ρ D) ≤ Nat.card V * Nat.card G := by
  obtain ⟨a,u,sep⟩ := m.cyclic
  choose τ t using fun f : Implementer.Linear ρ D => f.property
  let label (f : Implementer.Linear ρ D) := (f.val u,τ f a)
  have inj : Function.Injective label := by
    intro f h e
    have z : τ f a = τ h a := congrArg Prod.snd e
    refine Subtype.ext (sep _ _ _ (t f a) ?_ (congrArg Prod.fst e))
    rw [z]
    exact t h a
  have c := Nat.card_le_card_of_injective _ inj
  rwa [Nat.card_prod] at c

theorem Model.linear_bound [Finite G] [Finite V] (m : Model ρ F) :
    Nat.card (Implementer.Linear ρ D) ≤ Nat.card V ^ 2 * Nat.card G :=
  m.linear_count.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _))

end QIso.Supplement.Deletion
