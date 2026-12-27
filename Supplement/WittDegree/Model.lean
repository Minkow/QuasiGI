import Supplement.WittDegree.Bounds
import Supplement.LongCycle.Design

/-!
# Explicit actions for the two large Witt designs

The cardinality of the acting group can either be supplied
or deduced by exhibiting the design. No automorphism group,
generating pair or classification by group name is assumed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon Primitive Factors
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

def Presented (G : Type v) (X : Type u) [Group G] [MulAction G X] : Prop :=
  Action G X ∨
    (IsMultiplyPretransitive G X 4 ∧ ∃ S : Octads X 1, Preserves G S) ∨
    (IsMultiplyPretransitive G X 5 ∧ ∃ S : Octads X 2, Preserves G S)

def Model (G : Type v) [Group G] : Prop :=
  ∃ (Y : Type) (_ : Finite Y) (_ : MulAction G Y) (_ : FaithfulSMul G Y), Presented G Y

variable [Finite G] [IsSimpleGroup G] (na : Diagonal.Nonabelian G)
include na

theorem Presented.action [Finite X] [FaithfulSMul G X] (v : Presented G X) : Action G X := by
  rcases v with h|⟨t,S,d⟩|⟨t,S,d⟩
  · exact h
  · exact d.four t (even_action na)
  exact d.five t (even_action na)

theorem Model.pair (h : Model G) : ∃ x y : G, closure {x,y} = ⊤ := by
  obtain ⟨Y,_,_,_,v⟩ := h
  obtain ⟨x,y,_,_,t⟩ := (v.action na).generating
  exact ⟨x,y,t⟩

theorem Model.outer (h : Model G) : IsSolvable (Out G) := by
  obtain ⟨Y,_,_,_,v⟩ := h
  exact (v.action na).outer

theorem Model.test (h : Model G) : Threshold.Test G := by
  obtain ⟨Y,_,_,_,v⟩ := h
  exact (v.action na).test

theorem Model.component (v : Model G) (J : Subgroup (MulAut G)) (h : ContainsInner J)
    (B : Subgroup J) (miss : ¬ (Primitive.inside h).range ≤ B) :
    ComponentCost (Nat.card (J ⧸ B)) (bits J) := by
  obtain ⟨Y,_,_,_,w⟩ := v
  haveI : FaithfulSMul J (J ⧸ B) :=
    ⟨fun {_ _} e => coset_faithful h miss (Equiv.ext e)⟩
  exact (w.action na).component J h _

end QIso.Supplement.Witt
