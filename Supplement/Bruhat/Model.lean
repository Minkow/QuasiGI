import Supplement.Bruhat.Order
import Supplement.Pinning.Conclusion
import Supplement.RankOneKernel.Equivalence
import Supplement.Amalgam.Restriction
import Supplement.Split.Budget

/-!
# The four reductions for a simply laced fork

The hypotheses are a diagram specified by edges, a positive
integral form and generating rank-one homomorphisms with
rank-two relations. Their injectivity follows from those
relations and nontriviality. The other root groups, reflection
action, commutator relations and Cartan weights are derived.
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
    (Q : Form J) (_ : Shape Q), Nontrivial G ∧ Nonempty (SimpleMaps Q L G)

theorem model_iff_rankTwo : Model G ↔
    ∃ (J L : Type v) (_ : Fintype J) (_ : Field L) (_ : Finite L)
      (Q : Form J) (_ : Shape Q), Nonempty (RankTwo Q L G) := by
  constructor
  · rintro ⟨J,L,_,_,_,Q,S,t⟩
    exact ⟨J,L,inferInstance,inferInstance,inferInstance,Q,S,(maps_iff S).mp t⟩
  rintro ⟨J,L,_,_,_,Q,S,t⟩
  exact ⟨J,L,inferInstance,inferInstance,inferInstance,Q,S,(maps_iff S).mpr t⟩

theorem model_iff_local : Model G ↔
    ∃ (J L : Type v) (_ : Fintype J) (_ : Field L) (_ : Finite L)
      (Q : Form J) (_ : Shape Q), Nonempty (LocalData Q L G) := by
  rw [model_iff_rankTwo]
  simp only [rankTwo_iff_local]

namespace Model
variable (h : Model G)
include h

theorem data : ∃ (J L : Type v) (_ : Fintype J) (_ : Field L) (_ : Finite L)
    (Q : Form J) (_ : Shape Q) (D : LocalData Q L G), D.roots.Cartan := by
  obtain ⟨J,L,_,_,_,Q,S,⟨W⟩⟩ := model_iff_rankTwo.mp h
  obtain ⟨η,m⟩ := W.toLocal.exists_cartan
  exact ⟨J,L,inferInstance,inferInstance,inferInstance,Q,S,W.toLocal.repin η,m⟩

theorem pinned : Pinned G := by
  obtain ⟨J,L,_,_,_,Q,S,D,C⟩ := h.data
  exact ⟨J,L,inferInstance,inferInstance,inferInstance,Q,D.roots,S.fork D.obtuse,D.entry S C⟩

theorem pair : ∃ x y : G, closure {x,y} = ⊤ := h.pinned.pair

variable [Finite G] [IsSimpleGroup G]

theorem outer : IsSolvable (Out G) := by
  obtain ⟨J,L,_,_,_,Q,S,D,C⟩ := h.data
  exact LocalData.outer C S

theorem power : Power G (Nat.card (MulAut G)) := by
  obtain ⟨J,L,_,_,_,Q,S,D,C⟩ := h.data
  exact (LocalData.power C S).mono (LocalData.automorphisms C S)

theorem test : Threshold.Test G := h.power.test

theorem component (na : Nonabelian G) (J : Subgroup (MulAut G)) (m : ContainsInner J)
    {X : Type*} [Finite X] (ρ : J →* Perm X) (i : Function.Injective ρ) :
    ComponentCost (Nat.card X) (bits J) := h.power.component na J m ρ i
end Model

end QIso.Supplement.SimplyLaced
