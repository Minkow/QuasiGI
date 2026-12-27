import Supplement.OctagonWeights.Positions
import Supplement.OctagonWeights.Conjugate

/-!
# Torus action on the seven relevant root groups

The formulas hold on the entire Suzuki parameter pair. They
distinguish the action on the leading coordinate from the
action on the central one.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Suzuki
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F} {P : Link S G}

theorem reflect_conj {s : G} (i : s*s = 1) (g x : G) :
    MulAut.conj g (MulAut.conj s x) =
    MulAut.conj s (MulAut.conj (MulAut.conj s g) x) := by
  rw [←MulAut.mul_apply,←MulAut.mul_apply,←map_mul,←map_mul,
    MulAut.conj_apply s g,←mul_assoc,←mul_assoc,i,one_mul,
    inv_eq_of_mul_eq_one_left i]

namespace Weights
variable {g : G} {a b : Fˣ} (m : Weights P g a b)
include m

theorem linear (t : F) :
    MulAut.conj g (P.A0.X t) = P.A0.X (a*t) := m.left.pos t

theorem first_wing (p : F × F) :
    MulAut.conj g (P.B1.X p) = P.B1.X (stretch S (↑(a*b)) p) := by
  rw [Link.B1,Wing.at_shift,reflect_conj (s := P.A.s) (P.square true)]
  exact congrArg (MulAut.conj P.A.s) (m.atA.right.pos _)

variable [Finite F]

theorem right_line (t : F) :
    MulAut.conj g (P.A6.X t) = P.A6.X (↑(a*delta S b)*t) := by
  rw [Link.A6,Line.at_shift,reflect_conj P.B.involution,m.atB.linear]
  rfl

theorem left_line (t : F) :
    MulAut.conj g (P.A2.X t) = P.A2.X (↑(rho S a * delta S b)*t) := by
  have v : a⁻¹ * delta S (a*b) = rho S a * delta S b := by
    rw [map_mul,←mul_assoc,delta_eq,inv_mul_cancel_left]
  rw [Link.A2,Line.at_shift,reflect_conj (s := P.A.s) (P.square true),
    m.atA.right_line,v]
  rfl

theorem middle_line (t : F) :
    MulAut.conj g (P.A4.X t) = P.A4.X (↑(rho S a * rho S b^2)*t) := by
  have v : rho S (a * delta S b) * delta S b⁻¹ = rho S a * rho S b^2 := by
    rw [map_mul,map_inv,rho_delta,mul_assoc,mul_comm (delta S b),mul_inv_cancel_right]
  rw [Link.A4,Line.at_shift,reflect_conj P.B.involution,m.atB.left_line,v]
  rfl

theorem last_wing (p : F × F) :
    MulAut.conj g (P.B5.X p) = P.B5.X (stretch S (↑(a*rho S b)) p) := by
  have v : a * delta S b * b⁻¹ = a*rho S b := by
    rw [mul_assoc,delta_eq,mul_comm b,mul_inv_cancel_right]
  rw [Link.B5,Wing.at_shift,reflect_conj P.B.involution,m.atB.first_wing,v]
  rfl

theorem middle_wing (p : F × F) :
    MulAut.conj g (P.B3.X p) = P.B3.X (stretch S (↑(tau S a*rho S b)) p) := by
  have v : a⁻¹ * rho S (a*b) = tau S a * rho S b := by
    rw [map_mul,←mul_assoc,rho_eq,inv_mul_cancel_left]
  rw [Link.B3,Wing.at_shift,reflect_conj (s := P.A.s) (P.square true),m.atA.last_wing,v]
  rfl

end Weights

end QIso.Supplement.Octagon
