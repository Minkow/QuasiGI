import Supplement.RootBrackets.Vanish

/-!
# The two coroots in the split orientation

The short coroot acts on D by its own parameter, on C
by the inverse parameter and on E by its cube.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open Multiplicative

variable {P : Coordinates F F G}
namespace Apartment
variable (S : Apartment P) (cube : ∀ x, P.down x = x^3)
include S

theorem lift_identity (x : Fˣ) : P.lift x = x := Units.ext (S.included x)

theorem long_split (a : Fˣ) (x : F) : MulAut.conj (P.t 1 a) (P.C x) = P.C (↑a*x) := by
  rw [P.long_C,S.lift_identity]

include cube

theorem split_ratio (a : Fˣ) : P.ratio a = a := by
  rw [P.ratio_val,cube,S.lift_identity,pow_succ',mul_div_cancel_right]

theorem split_D (a b : Fˣ) (x : F) : MulAut.conj (P.t a b) (P.D x) = P.D (↑a*x) := by
  rw [P.D_weight,←P.ratio_val,S.split_ratio cube]

theorem split_C (a : Fˣ) (x : F) : MulAut.conj (P.t a 1) (P.C x) = P.C (↑a⁻¹*x) := by
  rw [P.paired_C,S.split_ratio cube]

omit S in
theorem split_E (a : Fˣ) (x : F) : MulAut.conj (P.t a 1) (P.E x) = P.E ((a:F)^3*x) := by
  rw [P.E_weight,cube,div_one,Units.val_pow_eq_pow_val]

omit S in
theorem split_norm (x : F) : P.N x = x^3 := by
  by_cases n : x = 0
  · simp [n]
  let a := Units.mk0 x n
  change P.N a = (a:F)^3
  rw [P.N_unit,cube,Units.val_pow_eq_pow_val]

end Apartment

end QIso.Supplement.Hexagon
