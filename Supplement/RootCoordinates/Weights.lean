import Supplement.RootCoordinates.Positive

/-!
# The four weights of the nonsimple positive roots

The highest long root Z has weight b. The weight of D depends
only on a and reduces to a when the short-to-long map is cubing
and the opposite map is the identity.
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

theorem C_weight (a : Kˣ) (b : Fˣ) (x : K) :
    MulAut.conj (P.t a b) (P.C x) = P.C (↑(a^2/P.lift (P.down a/b))*x) := by
  rw [C,second_cross,A,P.short_weight]
  rfl

theorem E_weight (a : Kˣ) (b : Fˣ) (x : F) :
    MulAut.conj (P.t a b) (P.E x) = P.E (↑(P.down a/b)*x) := by
  rw [E,first_cross,B,P.long_weight,map_div,P.cube,div_div_eq_mul_div,
    show b^3 = b^2*b from pow_succ _ _,←div_div,mul_div_cancel_left]
  rfl

theorem Z_weight (a : Kˣ) (b : Fˣ) (x : F) :
    MulAut.conj (P.t a b) (P.Z x) = P.Z (↑b*x) := by
  rw [Z,second_cross,E_weight,div_div_cancel]
  rfl

theorem D_weight (a : Kˣ) (b : Fˣ) (x : K) :
    MulAut.conj (P.t a b) (P.D x) = P.D (↑(P.lift (P.down a)/a^2)*x) := by
  have u : P.down (P.lift b/a) / b = b^2 / P.down a := by
    rw [map_div,P.cube,div_right_comm,show b^3 = b^2*b from pow_succ _ _,mul_div_cancel_right]
  rw [D,first_cross,C_weight,u,div_pow,map_div,map_pow,div_div_div_cancel_left]
  rfl

theorem long_D (b : Fˣ) (x : K) : MulAut.conj (P.t 1 b) (P.D x) = P.D x := by
  rw [D_weight]; simp

theorem long_E (b : Fˣ) (x : F) :
    MulAut.conj (P.t 1 b) (P.E x) = P.E (↑b⁻¹*x) := by rw [E_weight]; simp

theorem long_C (b : Fˣ) (x : K) :
    MulAut.conj (P.t 1 b) (P.C x) = P.C (↑(P.lift b)*x) := by rw [C_weight]; simp

end Coordinates

end QIso.Supplement.Hexagon
