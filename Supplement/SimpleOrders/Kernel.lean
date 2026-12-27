import Supplement.SimpleOrders.Weight
import Supplement.SimpleOrders.Conversion
import Quasigroup.CarryBudget

/-!
# The original budget for the matrix kernel

Only the primitive permutation price and the square bound for
a single simple factor enter here. They follow separately from
the local estimates.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SimpleOrders
open Factors Diagonal Overlap Subgroup Equiv Finset Primitive
universe u

open Carry Geometry Follow
variable {α : Type u} [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {o : Sheet H K} {l : List Axis.{u}} {d c : ℝ}

/-- The original allowance has eighty units of slack after this change. -/
theorem allowance (a : ℝ) : 40*linearConstant a + 80 = tableConstant a := by
  unfold tableConstant
  ring

theorem carry (a : Hit o) {w : ℝ} (m : PrimitivePrice.{u}) (j : PrimitiveLinear.{u} w)
    (choice : JointWeight.Choices.{u} 20) (size : LogSquare.{u}) (D : Cover a.group (space l).T)
    (cost : Cap D.silent (c*d)) (visible : H.level ≤ d) (hc : 0 ≤ c) :
    xi D.matrices.ker ≤ 5*tableConstant w*Real.sqrt c*(d*Real.sqrt d) := by
  haveI : Nonempty ↥H.S := H.present.to_subtype
  have p : 0 ≤ d := (logCount_nonneg _).trans visible
  have pos := linear_pos w
  have paid := mass m j choice (P.restrict H.closed) (kernelAction a D)
    (kernel_faithful _ _) (kernel_auto _ _)
  rw [Fintype.card_coe] at paid
  have b : omegaSum D.matrices.ker ≤ tableConstant w * d := by
    refine paid.trans ((mul_le_mul_of_nonneg_left visible (by positivity)).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith [allowance w]) p
  exact (h29 size (D.kernel cost)).trans ((mul_le_mul_of_nonneg_left b
    (by positivity : 0 ≤ 5*Real.sqrt (c*d))).trans
      (le_of_eq (by rw [Real.sqrt_mul hc]; ring)))

theorem Residual.laws (a : Residual.{u}) :
    Tensor.Problem.ClassicalFacts.{u,u,u} 40 ∧ PrimitivePrice.{u} ∧ LogSquare.{u} ∧
      JointWeight.AutBound.{u} 16 ∧ JointWeight.Choices.{u} 20 :=
  ⟨a.representations,a.local_bound.price,a.local_bound.simple,a.automorphisms,a.choices⟩

end QIso.Supplement.SimpleOrders
