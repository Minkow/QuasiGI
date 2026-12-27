import Supplement.Bruhat.Order
import Supplement.Split.Budget

/-!
# The four reductions for a simply laced fork

The hypotheses are a diagram specified by edges, a positive
integral form, local root-group data and the simple Cartan action.
No order, Sylow, diagram symmetry, central commutator formula
or Bruhat decomposition is supplied.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

open Equiv Primitive Factors Diagonal Fusion

def Model (G : Type v) [Group G] : Prop :=
  ∃ (J L : Type v) (_ : Fintype J) (_ : Field L) (_ : Finite L)
    (Q : Form J) (_ : Shape Q) (D : LocalData Q L G), D.roots.Cartan

namespace Model
variable (h : Model G)
include h

theorem pinned : Pinned G := by
  obtain ⟨J,L,_,_,_,Q,S,D,C⟩ := h
  exact ⟨J,L,inferInstance,inferInstance,inferInstance,Q,D.roots,S.fork D.obtuse,D.entry S C⟩

theorem pair : ∃ x y : G, closure {x,y} = ⊤ := h.pinned.pair

variable [Finite G] [IsSimpleGroup G]

theorem outer : IsSolvable (Out G) := by
  obtain ⟨J,L,_,_,_,Q,S,D,C⟩ := h
  exact LocalData.outer C S

theorem power : Power G (Nat.card (MulAut G)) := by
  obtain ⟨J,L,_,_,_,Q,S,D,C⟩ := h
  exact (LocalData.power C S).mono (LocalData.automorphisms C S)

theorem test : Threshold.Test G := h.power.test

theorem component (na : Nonabelian G) (J : Subgroup (MulAut G)) (m : ContainsInner J)
    {X : Type*} [Finite X] (ρ : J →* Perm X) (i : Function.Injective ρ) :
    ComponentCost (Nat.card X) (bits J) := h.power.component na J m ρ i
end Model

end QIso.Supplement.SimplyLaced
