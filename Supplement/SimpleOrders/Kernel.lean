import Supplement.JointWeight.Tables
import Supplement.JointWeight.Restriction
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

section
open JointWeight
variable {G α : Type u} [Group G] [Finite G] [Fintype α] [Nonempty α] {c : ℝ}

theorem mass (p : PrimitivePrice.{u}) (j : PrimitiveLinear.{u} c)
    (h : Choices.{u} 20) (P : Table α) (ρ : G →* Perm α)
    (faithful : Function.Injective ρ) (acts : ∀ g, P.Iso P (ρ g)) :
    omegaSum G ≤ 40*linearConstant c*Real.logb 2 (Fintype.card α) := by
  have b : 2 ≤ linearConstant c := by unfold linearConstant; linarith [le_max_right c 6]
  simpa only [show (2:ℝ)*20 = 40 by norm_num] using
    of_choices (by norm_num) h p.permutation (j.index_bound p).index b P ρ faithful acts

end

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

end QIso.Supplement.SimpleOrders
