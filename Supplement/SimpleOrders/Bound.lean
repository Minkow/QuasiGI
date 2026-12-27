import Supplement.JointWeight.Criteria

/-!
# One possible finite-group hypothesis

All remaining external information is an inequality on finite
nonabelian simple groups. There is no quantification over primitive
actions. The power 16 is a sufficient condition throughout.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SimpleOrders
open Factors Diagonal Overlap Subgroup Equiv Finset Primitive
universe u

open JointWeight

/-- A single order comparison with no action or representation as input. -/
def Bound (T : Type u) [Group T] [Nontrivial T] : Prop :=
  Nat.card (MulAut T) ≤ leastIndex T ^ 16

/-- A uniform sufficient statement. The classical exclusion uses
the actual projective models, including the allowed form types. -/
def Nonclassical : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T], Nonabelian T →
    (∀ l, ¬ Factors.Alternating T l) → ¬ ClassicalFrom 0 T → Bound T

/-- Additional presentations usable even without the sixteenth power.
Both the degree comparison and the local automorphism control are needed. -/
def Supported (T : Type u) [Group T] [Nontrivial T] : Prop :=
  Fusion.Power T (Nat.card (MulAut T)) ∧
    (Direct T ∨ Nat.card (Out T) ≤ leastIndex T)

/-- Only the residual simple groups require an external estimate. -/
def Residual : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T], Nonabelian T →
    (∀ l, ¬ Factors.Alternating T l) → ¬ ExplicitModel T → ¬ Supported T → Bound T

theorem Nonclassical.residual (h : Nonclassical.{u}) : Residual.{u} :=
  fun T _ _ _ na other c _ => h T na other (fun e => c (.inl e))

variable {T : Type u} [Group T] [Finite T] [IsSimpleGroup T]

theorem Bound.test (h : Bound T) : Threshold.Test T := by
  have m : leastIndex T ≤ Threshold.height (1 : T) :=
    (le_max_left _ _).trans (le_max_right _ _)
  exact ⟨1,h.trans ((Nat.pow_le_pow_right (leastIndex_pos T) (by decide : 16 ≤ 40)).trans
    (Nat.pow_le_pow_left m _))⟩

theorem Residual.test (h : Residual.{u}) : SimpleOrderInput.{u} := by
  intro J _ _ _ na other c _
  by_cases p : Supported J
  · exact p.1.test
  exact (h J na other c p).test

theorem Residual.representations (h : Residual.{u}) :
    Tensor.Problem.ClassicalFacts.{u,u,u} 40 where
  primitive p _ := primitive_of_test p h.test
  graphs p _ := projective_law p

end QIso.Supplement.SimpleOrders
