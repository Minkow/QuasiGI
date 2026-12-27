import Supplement.WittGeneration.Generate

/-!
# Counting the fixed points inside a single orbit

The fixed point count in an invariant subset is at most its
ambient counterpart. The congruence holds on the subset itself.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X] {p : ℕ} [Fact p.Prime] [Finite X]

theorem orbit_mod (x : X) {H : Subgroup G} (h : Nat.card H = p) :
    ∃ k ≤ Nat.card (Fix H X), Nat.card (orbit G x) ≡ k [MOD p] ∧
      (x ∈ Fix H X → 0 < k) := by
  let U : SubMulAction G X :=
    { carrier := orbit G x
      smul_mem' := by
        rintro a _ ⟨g,rfl⟩
        exact ⟨a*g,(mul_smul a g x)⟩ }
  let f (z : Fix H U) : Fix H X := ⟨z.val.val,fun a => congrArg Subtype.val (z.property a)⟩
  have m : Function.Injective f := by
    intro z w e
    exact Subtype.ext (Subtype.ext (congrArg (fun a : Fix H X => a.val) e))
  have c := (IsPGroup.of_card (p := p) (n := 1)
    (by rw [pow_one]; exact h)).card_modEq_card_fixedPoints U
  refine ⟨_,Nat.card_le_card_of_injective _ m,c,?_⟩
  intro k
  letI : Nonempty (Fix H U) := ⟨⟨⟨x,mem_orbit_self x⟩,fun a => Subtype.ext (k a)⟩⟩
  exact Nat.card_pos

omit [Finite X] in
theorem orbit_single {x : X} (e : Nat.card (orbit G x) = 1) :
    x ∈ Fix (⊤ : Subgroup G) X := by
  haveI := (Nat.card_eq_one_iff_unique.mp e).1
  exact fun a => congrArg Subtype.val (Subsingleton.elim
    (⟨a.val • x,a.val,rfl⟩ : orbit G x) ⟨x,mem_orbit_self _⟩)

end QIso.Supplement.Witt
