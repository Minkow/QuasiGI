import Supplement.Sections.Profile
import Supplement.Threshold.Input

/-!
# Alternative hypotheses using ordinary group orders and sections

These implications do not assert existence of the sections. They isolate
the required subgroup maps and order estimates from the rest of the proof.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Diagonal Sections
universe v

def SectionCover : Prop :=
  ∀ (T : Type v) [Group T] [Finite T] [IsSimpleGroup T], Nonabelian T →
    (∀ n, ¬ Factors.Alternating T n) → ¬ ExplicitModel T → Profile T (Nat.card T) 1

def AutCover : Prop :=
  ∀ (T : Type v) [Group T] [Finite T] [IsSimpleGroup T], Nonabelian T →
    (∀ n, ¬ Factors.Alternating T n) → ¬ ExplicitModel T →
      Profile T (Nat.card (MulAut T)) 2

theorem SectionCover.order (a : SectionCover.{v}) (p : PairInput.{v}) :
    SimpleOrderInput.{v} := by
  intro T _ _ _ na alt cl _
  exact (a T na alt cl).square.of_bound (Index.aut_pair (p.residual T na alt cl))

theorem AutCover.residual (a : AutCover.{v}) : SimpleOrderInput.{v} :=
  fun T _ _ _ na alt cl _ => (a T na alt cl).test

end QIso.Supplement
