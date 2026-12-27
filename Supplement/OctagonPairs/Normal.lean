import Supplement.OctagonWeights.Reflection
import Supplement.IndependentShears.Conclusion

/-!
# Normalizing one nontrivial pairing

A two-parameter torus transports one commutator to the
multiplication table of the field. The source and target
parameters need not have an additive first argument.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Suzuki Multiplicative
universe u v w

variable {F G : Type v} [Field F] [Group G]

def resize (L : Line F G) (u : F) : CentralCoordinates.Axis F G where
  toFun x := L.X (x.toAdd*u)
  map_one' := by change L.X (0*u) = 1; rw [zero_mul,L.zero]
  map_mul' x y := by
    change L.X ((x.toAdd+y.toAdd)*u) = _
    rw [add_mul,L.plus]

theorem at_resize (L : Line F G) (u t : F) :
    CentralCoordinates.root (resize L u) t = L.X (t*u) := rfl

def Homogeneous (X : F → G) (Y Z : Line F G) : Prop :=
  ∀ a b : Fˣ, ∃ g : G, (∀ t, MulAut.conj g (X t) = X (a*t)) ∧
    (∀ u, MulAut.conj g (Y.X u) = Y.X (b*u)) ∧
    ∀ v, MulAut.conj g (Z.X v) = Z.X (↑(a*b)*v)

theorem normalize {X : F → G} {Y Z : Line F G}
    (z : X 0 = 1) (m : Homogeneous X Y Z)
    {p q w : F} (k : ⁅X p,Y.X q⁆ = Z.X w) (t u : F) :
    ⁅X (t*p),Y.X (u*q)⁆ = Z.X (t*u*w) := by
  by_cases l : t = 0
  · simp [l,z]
  by_cases r : u = 0
  · simp [r]
  obtain ⟨g,a,b,c⟩ := m (Units.mk0 t l) (Units.mk0 u r)
  have e := congrArg (MulAut.conj g) k
  rw [map_commutatorElement,a,b,c] at e
  exact e

end QIso.Supplement.Octagon
