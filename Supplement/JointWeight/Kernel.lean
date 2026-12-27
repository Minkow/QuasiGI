import Supplement.JointWeight.Tables
import Quasigroup.CarryBudget

/-!
# The charge of the actual matrix kernel

The stronger weight estimate fits the unchanged budget used for
the remaining calls. The square-root conversion still uses the
primitive permutation theorem.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.JointWeight
open Factors Diagonal Overlap Subgroup Equiv Finset Primitive
universe u

theorem constant_le (a : ℝ) : constant a ≤ tableConstant a := by
  unfold constant tableConstant
  linarith [linear_pos a]

theorem kernel {G : Type u} [Group G] [Finite G] {α : Type u} [Fintype α] [Nonempty α]
    {a c d : ℝ} (maroti : PrimitivePrice.{u}) (jp : PrimitiveLinear.{u} a)
    (out : OuterMass.{u}) (size : PrimitiveSize.{u})
    (P : Table α) (ρ : G →* Perm α) (faithful : Function.Injective ρ)
    (acts : ∀ g, P.Iso P (ρ g)) (cap : Cap G (c*d))
    (hd : Real.logb 2 (Fintype.card α) ≤ d) (hc : 0 ≤ c) :
    xi G ≤ 5*constant a*Real.sqrt c*(d*Real.sqrt d) := by
  have pos : 0 ≤ constant a := by
    unfold constant
    have := linear_pos a
    positivity
  have w := (mass maroti jp out P ρ faithful acts).trans
    (mul_le_mul_of_nonneg_left hd pos)
  exact (h29 size cap).trans ((mul_le_mul_of_nonneg_left w
    (by positivity : 0 ≤ 5*Real.sqrt (c*d))).trans
      (le_of_eq (by rw [Real.sqrt_mul hc]; ring)))

open Carry Geometry Follow
variable {α : Type u} [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {o : Sheet H K} {l : List Axis.{u}} {d c : ℝ}

theorem carry (a : Hit o) {w : ℝ} (m : PrimitivePrice.{u}) (j : PrimitiveLinear.{u} w)
    (out : OuterMass.{u}) (size : PrimitiveSize.{u}) (D : Cover a.group (space l).T)
    (cost : Cap D.silent (c*d)) (visible : H.level ≤ d) (hc : 0 ≤ c) :
    xi D.matrices.ker ≤ 5*tableConstant w*Real.sqrt c*(d*Real.sqrt d) := by
  haveI : Nonempty ↥H.S := H.present.to_subtype
  have p : 0 ≤ d := (logCount_nonneg _).trans visible
  have t := kernel m j out size (P.restrict H.closed) (kernelAction a D)
    (kernel_faithful _ _) (kernel_auto _ _) (D.kernel cost)
    (by rw [Fintype.card_coe]; exact visible) hc
  exact t.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (constant_le w) (by norm_num)) (by positivity)) (by positivity))

end QIso.Supplement.JointWeight
