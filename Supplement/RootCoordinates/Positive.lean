import Supplement.RootCoordinates.Simple
import Supplement.Gallery.Root

/-!
# Positive root coordinates obtained by reflection

In angular order the roots are B, C, Z, D, E, A. Here A
corresponds to α and B to β. The other four groups are defined
as conjugates, so no additional parametrizations are assumed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open Multiplicative

namespace Coordinates
variable (P : Coordinates K F G)

def A := P.short.X
def B := P.long.X
def C (x : K) := MulAut.conj P.long.s (P.A x)
def E (x : F) := MulAut.conj P.short.s (P.B x)
def D (x : K) := MulAut.conj P.short.s (P.C x)
def Z (x : F) := MulAut.conj P.long.s (P.E x)

theorem C_plus (x y : K) : P.C (x+y) = P.C x * P.C y := by
  rw [C,A,Axis.plus,map_mul]
  rfl

theorem E_plus (x y : F) : P.E (x+y) = P.E x * P.E y := by
  rw [E,B,Axis.plus,map_mul]
  rfl

theorem D_plus (x y : K) : P.D (x+y) = P.D x * P.D y := by
  rw [D,C_plus,map_mul]
  rfl

theorem Z_plus (x y : F) : P.Z (x+y) = P.Z x * P.Z y := by
  rw [Z,E_plus,map_mul]
  rfl

@[simp] theorem init_C : P.C 0 = 1 := by simp [C,A]
@[simp] theorem init_E : P.E 0 = 1 := by simp [E,B]
@[simp] theorem init_D : P.D 0 = 1 := by simp [D]
@[simp] theorem init_Z : P.Z 0 = 1 := by simp [Z]

theorem Z_injective : Function.Injective P.Z :=
  (MulAut.conj P.long.s).injective.comp ((MulAut.conj P.short.s).injective.comp P.long.inj)

theorem D_injective : Function.Injective P.D :=
  (MulAut.conj P.short.s).injective.comp ((MulAut.conj P.long.s).injective.comp P.short.inj)

theorem cross {w h t : G} (a : MulAut.conj w h = t) (g : G) :
    MulAut.conj t (MulAut.conj w g) = MulAut.conj w (MulAut.conj h g) := by
  rw [MulAut.conj_apply] at a
  rw [←MulAut.mul_apply,←MulAut.mul_apply,←map_mul,←map_mul,←a,inv_mul_cancel_right]

theorem first_cross (a : Kˣ) (b : Fˣ) (x : G) :
    MulAut.conj (P.t a b) (MulAut.conj P.short.s x) =
      MulAut.conj P.short.s (MulAut.conj (P.t (P.lift b/a) b) x) := by
  apply cross
  rw [Axis.s,P.first,div_div_cancel]

theorem second_cross (a : Kˣ) (b : Fˣ) (x : G) :
    MulAut.conj (P.t a b) (MulAut.conj P.long.s x) =
      MulAut.conj P.long.s (MulAut.conj (P.t a (P.down a/b)) x) := by
  apply cross
  rw [Axis.s,P.second,div_div_cancel]

end Coordinates

end QIso.Supplement.Hexagon
