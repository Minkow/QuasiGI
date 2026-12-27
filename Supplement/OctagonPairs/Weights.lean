import Supplement.OctagonPairs.Normal

/-!
# Two possible sources for the multiplication pairing

On the first path the linear variable is at position zero.
On the other path the torus orbit of a single point of the
first wing supplies that variable.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Suzuki Multiplicative
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F}

namespace Link
variable (P : Link S G)
theorem long_weights [Finite F] : Homogeneous P.A0.X P.B5.C P.B3.C := by
  intro a b
  obtain ⟨u,h⟩ := rho_onto S ((rho S a)⁻¹*b)
  obtain ⟨v,k⟩ := rho_onto S u
  obtain ⟨g,j⟩ := P.characters a v
  refine ⟨g,j.linear,fun t => ?_,fun t => ?_⟩
  · rw [j.c5,k,h,mul_inv_cancel_left]
  rw [j.c3,k,h,delta_eq,mul_assoc,mul_inv_cancel_left]

def ray (p : F × F) (t : F) := P.B1.X (stretch S t p)

@[simp] theorem ray_zero (p : F × F) : P.ray p 0 = 1 := by
  simp [ray,stretch]
  exact P.B1.zero
@[simp] theorem ray_one (p : F × F) : P.ray p 1 = P.B1.X p := by rw [ray,stretch_one]

theorem short_weights [Finite F] (p : F × F) : Homogeneous (P.ray p) P.A4 P.B3.C := by
  intro a b
  obtain ⟨u,h⟩ := rho_onto S ((rho S a)⁻¹*b)
  obtain ⟨g,j⟩ := P.characters (a*u⁻¹) u
  have t : rho S (a*u⁻¹) * rho S u^2 = b := by
    rw [map_mul,map_inv,sq,mul_assoc,inv_mul_cancel_left,h,mul_inv_cancel_left]
  have v : delta S (a*u⁻¹) * rho S (rho S u) = a*b := by
    rw [rho_eq (a := rho S u),tau_rho,map_mul,map_inv,delta_eq,
      mul_comm (rho S u),mul_assoc,inv_mul_cancel_left,h,mul_assoc,mul_inv_cancel_left]
  refine ⟨g,fun z => ?_,fun z => by rw [j.middle_line,t],fun z => by rw [j.c3,v]⟩
  rw [ray,j.first_wing,inv_mul_cancel_right,stretch_mul,ray]

end Link

end QIso.Supplement.Octagon
