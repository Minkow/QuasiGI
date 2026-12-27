import Supplement.RootCoordinates.Action

/-!
# Two commutator product identities

The order in the first formula will matter when extracting
a coefficient modulo an invariant subgroup.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open Multiplicative

theorem bracket_left (x y z : G) :
    ⁅x*y,z⁆ = MulAut.conj x ⁅y,z⁆ * ⁅x,z⁆ := by
  simp only [commutatorElement_def,MulAut.conj_apply]
  group

theorem bracket_right (x y z : G) :
    ⁅x,y*z⁆ = ⁅x,y⁆ * MulAut.conj y ⁅x,z⁆ := by
  simp only [commutatorElement_def,MulAut.conj_apply]
  group

theorem bracket_sum_left {x y z : G} (h : Commute x ⁅y,z⁆) :
    ⁅x*y,z⁆ = ⁅y,z⁆ * ⁅x,z⁆ := by
  rw [bracket_left,MulAut.conj_apply,h.mul_inv_cancel]

theorem bracket_sum_right {x y z : G} (h : Commute y ⁅x,z⁆) :
    ⁅x,y*z⁆ = ⁅x,y⁆ * ⁅x,z⁆ := by
  rw [bracket_right,MulAut.conj_apply,h.mul_inv_cancel]

theorem central_bracket {g x y : G} (u : Commute g x) (v : Commute g y) :
    Commute g ⁅x,y⁆ := by
  rw [commutatorElement_def]
  exact ((u.mul_right v).mul_right u.inv_right).mul_right v.inv_right

namespace Coordinates
variable (P : Coordinates K F G)

theorem C_injective : Function.Injective P.C :=
  (MulAut.conj P.long.s).injective.comp P.short.inj

theorem E_injective : Function.Injective P.E :=
  (MulAut.conj P.short.s).injective.comp P.long.inj

theorem C_self (x y : K) : Commute (P.C x) (P.C y) := by
  show P.C x * P.C y = P.C y * P.C x
  rw [←P.C_plus,←P.C_plus,add_comm]

theorem E_self (x y : F) : Commute (P.E x) (P.E y) := by
  show P.E x * P.E y = P.E y * P.E x
  rw [←P.E_plus,←P.E_plus,add_comm]

theorem D_self (x y : K) : Commute (P.D x) (P.D y) := by
  show P.D x * P.D y = P.D y * P.D x
  rw [←P.D_plus,←P.D_plus,add_comm]

theorem Z_self (x y : F) : Commute (P.Z x) (P.Z y) := by
  show P.Z x * P.Z y = P.Z y * P.Z x
  rw [←P.Z_plus,←P.Z_plus,add_comm]

end Coordinates

end QIso.Supplement.Hexagon
