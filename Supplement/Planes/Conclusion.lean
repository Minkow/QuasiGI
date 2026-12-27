import Supplement.Planes.Presentation
import Supplement.Bruhat.Model
import Supplement.Residual

/-!
# All four reductions from unparametrized edge images
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

open A2 AxisMap

namespace Planes
open Equiv Primitive Diagonal Factors
variable {J : Type v} [Fintype J] {Q : Form J} [Finite K] [Nontrivial G]
  (W : Planes Q K G) (T : Shape Q)
include W T

theorem model : Model G :=
  ⟨J,K,inferInstance,inferInstance,inferInstance,Q,T,inferInstance,⟨W.maps T⟩⟩

theorem explicit : ExplicitModel G :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (W.model T)))))

theorem pair : ∃ x y : G, closure {x,y} = ⊤ := (W.model T).pair

variable [Finite G] [IsSimpleGroup G]

theorem outer : IsSolvable (Out G) := (W.model T).outer

theorem test : Threshold.Test G := (W.model T).test

theorem component (na : Nonabelian G) (H : Subgroup (MulAut G)) (m : ContainsInner H)
    {X : Type*} [Finite X] (ρ : H →* Perm X) (k : Function.Injective ρ) :
    ComponentCost (Nat.card X) (bits H) := (W.model T).component na H m ρ k

end Planes

end QIso.Supplement.SimplyLaced
