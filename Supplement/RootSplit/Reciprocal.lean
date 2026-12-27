import Supplement.RootSplit.Scalars
import Supplement.RootQuotient.Criterion

/-!
# The reversed shear in characteristic three

After cubing the two long parameters, the bracket of E
with Z is multiplication by a fixed scalar on the short
root D. The scalar is nonzero whenever the bracket is.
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
include cube

theorem reversed_formula {d : F} (h : ⁅P.E 1,P.Z 1⁆ = P.D d) (t x : F) :
    ⁅P.E (t^3),P.Z (x^3)⁆ = P.D (t*x*d) := by
  by_cases l : t = 0
  · simp [l,commutatorElement_def]
  by_cases r : x = 0
  · simp [r,commutatorElement_def]
  let a := Units.mk0 t l
  let b := Units.mk0 x r
  have m := congrArg (MulAut.conj (P.t (a*b) (b^3))) h
  rw [map_commutatorElement,P.E_weight,P.Z_weight,S.split_D cube,cube,mul_pow,
    mul_div_cancel_right,mul_one,mul_one,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,
    Units.val_mul] at m
  exact m

omit S in
theorem onto_cube [Finite F] (a : P.AdditiveNorm) : Function.Surjective (fun t : F => t^3) := by
  intro x
  obtain ⟨w,m⟩ := Finite.surjective_of_injective (P.injective_N a) x
  exact ⟨w,(split_norm cube w).symm.trans m⟩

variable [Finite G] [Finite F]

theorem reversed_shear (cd : ∀ x y, Commute (P.C x) (P.D y))
    (n : ¬ ∀ x y, Commute (P.E x) (P.Z y)) (u : F) :
    ∃ t : F, ∀ x, ⁅P.E t,P.Z (x^3)⁆ = P.D (u*x) := by
  obtain ⟨d,h⟩ := S.ez_coeff 1 1
  have v := S.reversed_formula cube h
  have q : d ≠ 0 := by
    intro r
    apply n
    intro x y
    have k := onto_cube cube (S.additive_of_cd cd)
    obtain ⟨w,rfl⟩ := k x
    obtain ⟨a,rfl⟩ := k y
    exact commutatorElement_eq_one_iff_commute.mp (by rw [v,r,mul_zero,P.init_D])
  exact ⟨(u/d)^3,fun x => by rw [v,mul_right_comm,div_mul_cancel₀ _ q]⟩

end Apartment

end QIso.Supplement.Hexagon
