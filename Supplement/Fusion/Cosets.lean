import Supplement.Bases.Reduction
import Supplement.Fusion.Power

/-!
# Restricting the short-base hypothesis

It suffices to give short bases in the relevant coset actions of the
remaining simple groups. A fused central subgroup with enough paired
directions handles both estimates without supplying any base.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement
open Subgroup Primitive Factors Diagonal Overlap
universe v

def RemainingBases : Prop :=
  ∀ (T : Type v) [Group T] [Finite T] [IsSimpleGroup T], Nonabelian T →
    (∀ l, ¬ Factors.Alternating T l) → ¬ ExplicitModel T →
    ¬ Fusion.Power T (Nat.card (MulAut T)) →
    Bases.OnCosets T

theorem BaseInput.remaining (a : BaseInput.{v}) : RemainingBases.{v} :=
  fun _ _ _ _ na other cl _ _ h _ m miss y => a.cosets na other cl h m miss y

theorem RemainingBases.order (a : RemainingBases.{v}) : OrderInput.{v} := by
  intro T _ _ _ na other cl J h B m miss y
  rw [B.index_eq_card]
  by_cases w : Fusion.Power T (Nat.card (MulAut T))
  · exact w.component na J h _ (coset_faithful h miss)
  exact (a T na other cl w J h B m miss y).cost (coset_faithful h miss) y

theorem RemainingBases.test_of_bound (a : RemainingBases.{v})
    (h : ∀ (T : Type v) [Group T] [Finite T] [IsSimpleGroup T], Nonabelian T →
      (∀ l, ¬ Factors.Alternating T l) → ¬ ExplicitModel T →
      Nat.card (MulAut T) ≤ Nat.card T ^ 2) :
    SimpleOrderInput.{v} := by
  intro T _ _ _ na other cl _
  by_cases w : Fusion.Power T (Nat.card (MulAut T))
  · exact w.test
  exact (Bases.square ((a T na other cl w).minimum na)).of_bound
    (h T na other cl)

end QIso.Supplement
