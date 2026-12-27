import Supplement.Index.SmallClassical
import Supplement.RankTwo.Component
import Supplement.Suzuki.Cost
import Supplement.Ree.Cost
import Supplement.Residual
import Supplement.Primitive.Compatibility
import Supplement.BinaryStrings.Conclusion
import Supplement.OctagonPairs.Conclusion

/-!
# Restricting the order hypothesis

On classical models restrict the faithful coset action to the inner
group. Small orders are treated on the actual acting subgroup.
The Suzuki, Ree, hexagon, fork, two-length and octagon presentations
use the same restriction. The Witt actions use transitivity on the
cosets as well. Only the remaining nonalternating groups above the
cutoff require an order hypothesis.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement
open Subgroup Factors Diagonal Primitive
universe u

def OrderInput : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T], Nonabelian T →
    (∀ l, ¬ Factors.Alternating T l) → ¬ ExplicitModel T →
      ∀ (J : Subgroup (MulAut T)) (h : ContainsInner J) (B : Subgroup J), IsCoatom B →
        ¬ (Primitive.inside h).range ≤ B → 2^26 < Nat.card J → ComponentCost B.index (bits J)

private theorem small_component {T : Type u} [Group T] [Finite T] [IsSimpleGroup T]
    (na : Nonabelian T) (J : Subgroup (MulAut T)) (h : ContainsInner J) (B : Subgroup J)
    (miss : ¬ (Primitive.inside h).range ≤ B) (v : ¬ 2^26 < Nat.card J) :
    ComponentCost B.index (bits J) := by
  let f := MulAction.toPermHom J (J ⧸ B)
  have inj : Function.Injective f := coset_faithful h miss
  have b := monotone Nat.card_pos (le_of_not_gt v)
  rw [lg_pow,show lg 2 = 1 by simp [lg],mul_one] at b
  norm_num at b
  have e := coset_degree h na miss
  rw [B.index_eq_card] at e ⊢
  exact Index.small_action f inj e b

theorem ExplicitModel.local_bound {T : Type u} [Group T] [Finite T] [IsSimpleGroup T]
    (k : ExplicitModel T) (na : Nonabelian T) (other : ∀ l, ¬ Factors.Alternating T l)
    (J : Subgroup (MulAut T)) (h : ContainsInner J) (B : Subgroup J)
    (miss : ¬ (Primitive.inside h).range ≤ B) : ComponentCost B.index (bits J) := by
  let f := MulAction.toPermHom J (J ⧸ B)
  have inj : Function.Injective f := coset_faithful h miss
  by_cases v : 2^26 < Nat.card J
  · rw [B.index_eq_card]
    rcases k with c|s|r|z|w|d|o|a
    · rcases c.reduced na with l|g|u|a|r
      · exact l.order na J h f inj
      · exact g.component na J h f inj
      · exact u.component na J h f inj v
      · exact (other 6 a).elim
      exact r.component na J h f inj v
    · exact s.component J h f inj v
    · exact r.component J h f inj
    · exact z.component J h f inj v
    · exact w.component na J h f inj
    · exact d.power.component na J h f inj
    · exact o.power.component na J h f inj
    exact a.component na J h B miss
  exact small_component na J h B miss v

theorem OrderInput.components (a : OrderInput.{u}) : ComponentInput.{u} := by
  intro T _ _ _ na other J h B m miss
  by_cases k : ExplicitModel T
  · exact k.local_bound na other J h B miss
  by_cases v : 2^26 < Nat.card J
  · exact a T na other k J h B m miss v
  exact small_component na J h B miss v

theorem OrderInput.full (a : OrderInput.{u}) : Factors.PrimitiveSize.{u} := a.components.full

theorem ComponentInput.restrict (a : ComponentInput.{u}) : OrderInput.{u} :=
  fun T _ _ _ na other _ J h B m miss _ => a T na other J h B m miss

theorem OrderInput.of_full (a : Factors.PrimitiveSize.{u}) : OrderInput.{u} :=
  (ComponentInput.of_full a).restrict

theorem order_iff_primitive : OrderInput.{u} ↔ Factors.PrimitiveSize.{u} :=
  ⟨OrderInput.full,OrderInput.of_full⟩

end QIso.Supplement
