import Supplement.Index.SmallClassical
import Supplement.Primitive.Compatibility

/-!
# Restricting the order hypothesis

For projective linear groups, unitary three-spaces and classical
models from dimension five, restrict the faithful coset action to
the inner group.
Small orders are treated on the actual acting subgroup.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement
open Subgroup Factors Diagonal Primitive
universe u

def OrderInput : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T], Nonabelian T →
    (∀ l, ¬ Factors.Alternating T l) → ¬ SLImage T → ¬ ClassicalFrom 5 T → ¬ Unital.Image T →
      ∀ (J : Subgroup (MulAut T)) (h : ContainsInner J) (B : Subgroup J), IsCoatom B →
        ¬ (Primitive.inside h).range ≤ B → 2^26 < Nat.card J → ComponentCost B.index (bits J)

theorem OrderInput.components (a : OrderInput.{u}) : ComponentInput.{u} := by
  intro T _ _ _ na other J h B m miss
  let f := MulAction.toPermHom J (J ⧸ B)
  have inj : Function.Injective f := coset_faithful h miss
  by_cases l : SLImage T
  · rw [B.index_eq_card]
    exact l.order na J h f inj
  by_cases c : ClassicalFrom 5 T
  · rw [B.index_eq_card]
    exact c.component na J h f inj
  by_cases v : 2^26 < Nat.card J
  · by_cases u : Unital.Image T
    · rw [B.index_eq_card]
      exact u.component na J h f inj v
    exact a T na other l c u J h B m miss v
  have b := monotone Nat.card_pos (le_of_not_gt v)
  rw [lg_pow,show lg 2 = 1 by simp [lg],mul_one] at b
  norm_num at b
  have e := coset_degree h na miss
  rw [B.index_eq_card] at e ⊢
  exact Index.small_action f inj e b

theorem OrderInput.full (a : OrderInput.{u}) : Factors.PrimitiveSize.{u} := a.components.full

theorem ComponentInput.restrict (a : ComponentInput.{u}) : OrderInput.{u} :=
  fun T _ _ _ na other _ _ _ J h B m miss _ => a T na other J h B m miss

theorem OrderInput.of_full (a : Factors.PrimitiveSize.{u}) : OrderInput.{u} :=
  (ComponentInput.of_full a).restrict

theorem order_iff_primitive : OrderInput.{u} ↔ Factors.PrimitiveSize.{u} :=
  ⟨OrderInput.full,OrderInput.of_full⟩

end QIso.Supplement
