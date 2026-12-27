import Supplement.JointWeight.Bounds
import Supplement.Fusion.Cosets
import Supplement.Threshold.Primitive
import Supplement.Realization.Conclusion
import Quasigroup.JointClassification

/-!
# Two residual finite-group estimates

An automorphism order estimate and a solvable outer group suffice.
The chamber argument gives both without pinned generators. On the
remaining socles use one outer order estimate. The short-base
assumption is restricted independently.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.JointWeight
open Factors Diagonal Overlap Subgroup Equiv Finset Primitive
universe u

/-- Presentations for which both estimates are available internally. -/
def Direct (T : Type u) [Group T] : Prop :=
  (∃ l, Factors.Alternating T l) ∨ ExplicitModel T ∨ Hexagon.Covered T ∨ Panels.Covered T

def RemainingOuter : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T], Nonabelian T →
    ¬ Direct T → Nat.card (Out T) ≤ leastIndex T

theorem OuterOrder.remaining (o : OuterOrder.{u}) : RemainingOuter.{u} :=
  fun T _ _ _ na _ => o T na

variable {T : Type u} [Group T] [Finite T] [IsSimpleGroup T]

theorem Direct.square (d : Direct T) (na : Nonabelian T) :
    Nat.card (MulAut T) ≤ Nat.card T ^ 2 := by
  rcases d with ⟨l,h,⟨e⟩⟩|c|h|p
  · exact Index.aut_pair (pair_transport e.symm
      (AltAction.pair (I := Fin l) (by rwa [Fintype.card_fin])))
  · exact Index.aut_pair (c.pair na)
  · exact Index.aut_pair h.pinned.pair
  exact p.square

theorem Direct.soluble (d : Direct T) (na : Nonabelian T) : IsSolvable (Out T) := by
  rcases d with ⟨l,h,⟨e⟩⟩|c|h|p
  · exact Outer.transport e.symm (AltAction.solvable (I := Fin l) (by rwa [Fintype.card_fin]))
  · exact c.outer na
  · exact h.solvable
  exact p.solvable

theorem RemainingOuter.square (o : RemainingOuter.{u}) : AutSquare.{u} := by
  intro U _ _ _ na
  by_cases d : Direct U
  · exact d.square na
  exact square_of_order (o U na d)

theorem RemainingOuter.mass (o : RemainingOuter.{u}) : OuterMass.{u} := by
  intro U _ _ _ na
  by_cases d : Direct U
  · haveI := d.soluble na
    rw [xi_soluble]
    exact zero_le_one.trans (one_bit (leastIndex_two U))
  exact (xi_le_bits _).trans (monotone Nat.card_pos (o U na d))

theorem test (b : RemainingBases.{u}) (a : AutSquare.{u}) : SimpleOrderInput.{u} :=
  b.test_of_bound fun U _ _ _ na _ _ => a U na

theorem representations (b : RemainingBases.{u}) (a : AutSquare.{u}) :
    Tensor.Problem.ClassicalFacts.{u,u,u} 40 where
  primitive p _ := primitive_of_test p (test b a)
  graphs p _ := projective_law p

theorem facts (b : RemainingBases.{u}) (o : RemainingOuter.{u}) :
    Tensor.Problem.ClassicalFacts.{u,u,u} 40 ∧ PrimitiveSize.{u} ∧ AutSquare.{u} ∧ OuterMass.{u} :=
  ⟨representations b o.square,b.order.full,o.square,o.mass⟩

end QIso.Supplement.JointWeight
