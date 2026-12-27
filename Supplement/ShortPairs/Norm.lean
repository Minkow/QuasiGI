import Supplement.PairedForms.Frobenius
import Mathlib.FieldTheory.Finite.Trace

/-!
# The polarization of the norm in degree two

Apply the finite-field product formula including in
characteristic two. The relative Frobenius is additive.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
universe u v w

namespace Quadratic
variable {F K : Type v} [Field F] [Field K] [Algebra F K] [Finite K]

theorem formula (d : Module.finrank F K = 2) (x : K) :
    algebraMap F K (Algebra.norm F x) = x * x^Nat.card F := by
  rw [FiniteField.algebraMap_norm_eq_prod_pow,d,Finset.prod_range_succ,Finset.prod_range_succ]
  simp

theorem polar [Finite F] (d : Module.finrank F K = 2) (x y : K) (a : F)
    (h : x*y^Nat.card F + x^Nat.card F*y = algebraMap F K a) :
    Algebra.norm F (x+y) - Algebra.norm F y - Algebra.norm F x = a := by
  have j : (x+y)^Nat.card F = x^Nat.card F + y^Nat.card F := by
    letI := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card]
    exact map_add (FiniteField.frobeniusAlgEquivOfAlgebraic F K) x y
  apply (algebraMap F K).injective
  rw [map_sub,map_sub,formula d,formula d,formula d,j,←h]
  ring

end Quadratic

end QIso.Supplement.TwoLengths
