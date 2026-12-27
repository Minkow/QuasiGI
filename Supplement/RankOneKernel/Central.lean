import Supplement.RankOneKernel.Cell
import Supplement.RankOneKernel.Neighbor

/-!
# A kernel is scalar

The rank-two action rules out the open cell. Apply this to
the matrix and two conjugates to eliminate the two off-diagonal
entries and equate the diagonal entries.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe v
variable {K G : Type v} [Field K] [Group G]

namespace AxisMap
open Pin StringLaw
variable {f g : SL(2,K) →* G}

namespace Neighbor
variable (h : Neighbor f g)
include h

theorem upper {z : SL(2,K)} (e : f z = 1) : z.val 1 0 = 0 := by
  by_contra n
  obtain ⟨a,b,c,d⟩ := cell n
  have m : f (turn (std K) c) ∈ X f := by
    rw [←d,map_mul,map_mul,e,mul_one]
    exact mul_mem (x_mem f a) (x_mem f b)
  have t := move_iff.mpr (normalizes (h.first.le.trans bot_le) m)
  apply h.distinct
  have r := h.move_turn c
  have q := congrArg (move (f (turn (std K) c))⁻¹) (r.trans t.symm)
  rwa [move_inv,move_inv] at q

theorem triangular {z : SL(2,K)} (e : f z = 1) (u : SL(2,K)) :
    (u*z*u⁻¹).val 1 0 = 0 := by
  apply h.upper
  rw [map_mul,map_mul,map_inv,e,mul_one,mul_inv_cancel]

theorem scalar {z : SL(2,K)} (e : f z = 1) :
    z.val 1 0 = 0 ∧ z.val 0 1 = 0 ∧ z.val 0 0 = z.val 1 1 := by
  have t := h.upper e
  have m := h.triangular e (std K).s
  have a : z.val 0 1 = 0 := by
    rw [Axis.s,Axis.reflection,mul_inv_rev,mul_inv_rev,
      ←Axis.neg,←Axis.opposite_neg] at m
    simpa [Axis.X,Axis.Y,Axis.upper,Axis.lower,std,Matrix.mul_apply,
      Matrix.vecMul,dotProduct,Fin.sum_univ_two] using m
  have b := h.triangular e ((std K).Y 1)
  rw [←Axis.opposite_neg] at b
  refine ⟨t,a,?_⟩
  simp [Axis.Y,Axis.lower,std,Matrix.mul_apply,Matrix.vecMul,dotProduct,
    Fin.sum_univ_two,t,a] at b
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact b)

theorem center_case {z : SL(2,K)} (e : f z = 1) (n : z ≠ 1) :
    (2:K) ≠ 0 ∧ s f * s f = 1 := by
  obtain ⟨a,b,c⟩ := h.scalar e
  have t := z.property
  rw [Matrix.det_fin_two,←c,a,mul_zero,sub_zero,←pow_two] at t
  have d : z.val 0 0 ≠ 1 := by
    intro m
    apply n
    apply Subtype.ext
    rw [Matrix.eta_fin_two z.val,←c,m,a,b]
    exact Matrix.one_fin_two.symm
  have w : z.val 0 0 = -1 := (sq_eq_one_iff.mp t).resolve_left d
  constructor
  · intro zero
    exact d (w.trans (neg_eq_iff_add_eq_zero.mpr (by rw [one_add_one_eq_two,zero])))
  have k : (std K).s * (std K).s = z := by
    rw [Axis.s_square]
    apply Subtype.ext
    rw [Matrix.eta_fin_two z.val,←c,w,a,b]
    simp [Axis.scale,std]
  unfold s
  rw [←map_mul,k,e]

end Neighbor

end AxisMap

end QIso.Supplement.SimplyLaced
