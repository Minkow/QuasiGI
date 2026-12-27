import Supplement.RootBrackets.Vanish

/-!
# The commutator pairing in the short field

A torus acting reciprocally on C and D fixes Z.
Consequently the coefficient depends on the product of
the parameters. A second coroot gives base-field linearity.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open Multiplicative

variable [Algebra F K] {L : Edge F K} {C : Coroots L G}
variable {P : Coordinates K F G} {i : Bool}
namespace Apartment
variable (S : Apartment P)
include S
variable [Finite G]

def coefficient (x : K) := (S.cd_coeff x 1).choose

theorem coeff_at (x : K) : ⁅P.C x,P.D 1⁆ = P.Z (S.coefficient x) :=
  (S.cd_coeff x 1).choose_spec

theorem coeff_zero : S.coefficient 0 = 0 := by
  apply P.Z_injective
  simp [←S.coeff_at,commutatorElement_def]

theorem coeff_add (x y : K) :
    S.coefficient (x+y) = S.coefficient x + S.coefficient y := by
  apply P.Z_injective
  rw [←S.coeff_at,add_comm,P.C_plus,bracket_sum_left,P.Z_plus,S.coeff_at,S.coeff_at]
  rw [S.coeff_at]
  exact S.CZ _ _

theorem coeff_smul (a : F) (x : K) : S.coefficient (a • x) = a • S.coefficient x := by
  by_cases n : a = 0
  · simp [n,S.coeff_zero]
  let b := Units.mk0 a n
  have h := congrArg (MulAut.conj (P.t 1 b)) (S.coeff_at x)
  rw [map_commutatorElement,P.long_C,P.long_D,P.Z_weight,S.included,S.coeff_at] at h
  apply P.Z_injective
  rw [Algebra.smul_def,smul_eq_mul]
  exact h

def pairing : K →ₗ[F] F where
  toFun := S.coefficient
  map_add' := S.coeff_add
  map_smul' := S.coeff_smul

theorem product [Finite K] (x y : K) : ⁅P.C x,P.D y⁆ = P.Z (S.pairing (x*y)) := by
  change _ = P.Z (S.coefficient _)
  by_cases n : y = 0
  · simp [n,S.coeff_zero,commutatorElement_def]
  let t := Units.mk0 y n
  obtain ⟨a,r⟩ := S.ratio_onto t
  have m := congrArg (MulAut.conj (P.t a 1)) (S.coeff_at (x*t))
  rw [map_commutatorElement,P.paired_C,P.paired_D,P.fixed_Z,r,mul_one,mul_left_comm,
    ←Units.val_mul,inv_mul_cancel,Units.val_one,mul_one] at m
  exact m

end Apartment

end QIso.Supplement.Hexagon
