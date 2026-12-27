import Supplement.OctagonWeights.Scalars

/-!
# Central characters and a fixed reflection

The character on the middle line is onto even with the right
character set to one. The corresponding torus elements commute
with the right reflection.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Suzuki
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F} {P : Link S G}

namespace Weights
variable {g : G} {a b : Fˣ} (m : Weights P g a b)
include m

theorem c1 (t : F) :
    MulAut.conj g (P.B1.C.X t) = P.B1.C.X (↑(rho S (a*b))*t) := by
  rw [Wing.central,m.first_wing,stretch,mul_zero]
  rfl

variable [Finite F]

theorem c5 (t : F) :
    MulAut.conj g (P.B5.C.X t) = P.B5.C.X (↑(rho S a * rho S (rho S b))*t) := by
  rw [Wing.central,m.last_wing,stretch,mul_zero,←map_mul]
  rfl

theorem c3 (t : F) :
    MulAut.conj g (P.B3.C.X t) = P.B3.C.X (↑(delta S a * rho S (rho S b))*t) := by
  rw [Wing.central,m.middle_wing,stretch,mul_zero,←rho_tau,←map_mul]
  rfl

end Weights

theorem delta_onto [Finite F] : Function.Surjective (delta S) := by
  intro x
  obtain ⟨a,rfl⟩ := rho_onto S x
  obtain ⟨b,rfl⟩ := tau_onto S a
  exact ⟨b,(rho_tau S b).symm⟩

theorem Link.scale_middle [Finite F] (P : Link S G) (x : Fˣ) :
    ∃ g : G, Commute g P.B.s ∧ ∀ t, MulAut.conj g (P.B3.C.X t) = P.B3.C.X (x*t) := by
  obtain ⟨a,rfl⟩ := delta_onto (S := S) x
  obtain ⟨g,h⟩ := P.characters a 1
  refine ⟨g,h.right.identity rfl ⟨_,rfl⟩,fun t => ?_⟩
  rw [h.c3,map_one,map_one,mul_one]

end QIso.Supplement.Octagon
