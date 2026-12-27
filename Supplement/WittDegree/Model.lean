import Supplement.PlaneAction.Bounds
import Supplement.PlaneDesign.Order
import Supplement.SmallWitt.Bounds

/-!
# Five actions from the two Witt designs and their derivatives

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
  Action G X ∨ Plane G X ∨
    (IsMultiplyPretransitive G X 3 ∧ ∃ S : Octads X 0, Preserves G S) ∨
    (IsMultiplyPretransitive G X 4 ∧ ∃ S : Octads X 1, Preserves G S) ∨
    (IsMultiplyPretransitive G X 5 ∧ ∃ S : Octads X 2, Preserves G S)

def LittlePresented (G : Type v) (X : Type u) [Group G] [MulAction G X] : Prop :=
  Eleven G X ∨ Twelve G X ∨
    (IsMultiplyPretransitive G X 4 ∧ ∃ S : Little X 0, PreservesLittle G S) ∨
    (IsMultiplyPretransitive G X 5 ∧ ∃ S : Little X 1, PreservesLittle G S)

def Model (G : Type v) [Group G] : Prop :=
  ∃ (Y : Type) (_ : Finite Y) (_ : MulAction G Y) (_ : FaithfulSMul G Y),
    Presented G Y ∨ LittlePresented G Y

variable [Finite G] [IsSimpleGroup G] (na : Diagonal.Nonabelian G)
include na

theorem Presented.action [Finite X] [FaithfulSMul G X] (v : Presented G X) :
    Action G X ∨ Plane G X := by
  rcases v with h|h|⟨t,S,d⟩|⟨t,S,d⟩|⟨t,S,d⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr (d.three t (even_action na))
  · exact Or.inl (d.four t (even_action na))
  exact Or.inl (d.five t (even_action na))

theorem LittlePresented.action [Finite X] [FaithfulSMul G X] (v : LittlePresented G X) :
    Eleven G X ∨ Twelve G X := by
  rcases v with h|h|⟨t,S,d⟩|⟨t,S,d⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inl (d.eleven (even_action na) t)
  exact Or.inr (d.twelve (even_action na) t)

theorem Model.actions (m : Model G) :
    ∃ (Y : Type) (_ : Finite Y) (_ : MulAction G Y) (_ : FaithfulSMul G Y),
      (Action G Y ∨ Plane G Y) ∨ (Eleven G Y ∨ Twelve G Y) := by
  obtain ⟨Y,l,e,f,v⟩ := m
  exact ⟨Y,l,e,f,v.imp (Presented.action na) (LittlePresented.action na)⟩

theorem Model.pair (h : Model G) : ∃ x y : G, closure {x,y} = ⊤ := by
  obtain ⟨Y,_,_,_,(a|a)|(a|a)⟩ := h.actions na
  · obtain ⟨x,y,_,_,t⟩ := a.generating
    exact ⟨x,y,t⟩
  · exact a.pair
  · exact a.pair
  exact a.pair

theorem Model.outer (h : Model G) : IsSolvable (Out G) := by
  obtain ⟨Y,_,_,_,(a|a)|(a|a)⟩ := h.actions na <;> exact a.outer

theorem Model.test (h : Model G) : Threshold.Test G := by
  obtain ⟨Y,_,_,_,(a|a)|(a|a)⟩ := h.actions na <;> exact a.test

theorem Model.component (v : Model G) (J : Subgroup (MulAut G)) (h : ContainsInner J)
    (B : Subgroup J) (miss : ¬ (Primitive.inside h).range ≤ B) :
    ComponentCost (Nat.card (J ⧸ B)) (bits J) := by
  haveI : FaithfulSMul J (J ⧸ B) :=
    ⟨fun {_ _} e => coset_faithful h miss (Equiv.ext e)⟩
  obtain ⟨Y,_,_,_,(a|a)|(a|a)⟩ := v.actions na
  · exact a.component J h _
  all_goals exact a.component na J h B miss

end QIso.Supplement.Witt
