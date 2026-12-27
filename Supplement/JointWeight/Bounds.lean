import Quasigroup.FactorTheorem
import Quasigroup.SolubleCut
import Supplement.Primitive.Estimates
import Supplement.AutomorphismCounts

/-!
# The outer order as an alternative finite-group input

For the weight bound it suffices to charge the nonabelian part of
the outer group. For a soluble cut and for tracking an isomorphism
only the square bound on the automorphism group is needed.
Both estimates follow from one outer order bound. This file does
not assume that classification result as a Lean axiom.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.JointWeight
open Factors Diagonal Overlap Subgroup Equiv Finset Primitive
universe u

def OuterOrder : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T], Nonabelian T →
    Nat.card (Out T) ≤ leastIndex T

def OuterMass : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T], Nonabelian T →
    xi (Out T) ≤ lg (leastIndex T)

def AutSquare : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T], Nonabelian T →
    Nat.card (MulAut T) ≤ Nat.card T ^ 2

theorem OuterOrder.mass (a : OuterOrder.{u}) : OuterMass.{u} := by
  intro T _ _ _ na
  exact (xi_le_bits _).trans (monotone Nat.card_pos (a T na))

theorem square_of_order {T : Type u} [Group T] [Finite T] [Nontrivial T]
    (a : Nat.card (Out T) ≤ leastIndex T) : Nat.card (MulAut T) ≤ Nat.card T ^ 2 := by
  have d := leastIndex_le (bot_ne_top (α := Subgroup T))
  rw [index_bot] at d
  have h : Nat.card (inners T) ≤ Nat.card T :=
    Nat.card_le_card_of_surjective _ (MulAut.conj : T →* MulAut T).rangeRestrict_surjective
  rw [sq,←(inners T).index_mul_card,index_eq_card]
  exact Nat.mul_le_mul (a.trans d) h

theorem OuterOrder.square (a : OuterOrder.{u}) : AutSquare.{u} :=
  fun T _ _ _ na => square_of_order (a T na)

theorem OuterMass.of_schreier (a : Schreier.{u}) : OuterMass.{u} := by
  intro T _ _ _ na
  haveI := a T na
  rw [xi_soluble]
  exact zero_le_one.trans (one_bit (leastIndex_two T))

theorem AutSquare.of_pairs (a : PairGeneration.{u}) : AutSquare.{u} :=
  fun T _ _ _ na => Index.aut_pair (a T na)

end QIso.Supplement.JointWeight
