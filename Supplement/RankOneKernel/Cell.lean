import Supplement.RankOneKernel.Image

/-!
# Moving an element off the upper triangular subgroup into a turn

Left and right upper translations kill the two diagonal
entries whenever the lower left entry is nonzero.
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

variable {z : SL(2,K)}

theorem turn_matrix (a : Kˣ) :
    (turn (std K) a).val = !![0,↑a;-(↑(a⁻¹) : K),0] := by
  rw [Pin.word]
  simp [Axis.X,Axis.Y,Axis.upper,Axis.lower,std]

theorem off_diagonal (u : z.val 0 0 = 0) (v : z.val 1 1 = 0) :
    ∃ a : Kˣ, z = turn (std K) a := by
  have h := z.property
  rw [Matrix.det_fin_two,u,zero_mul,zero_sub,neg_eq_iff_eq_neg] at h
  have k : z.val 0 1 ≠ 0 := left_ne_zero_of_mul (h.trans_ne (neg_ne_zero.mpr one_ne_zero))
  let a := Units.mk0 _ k
  have b : z.val 1 0 = -(↑(a⁻¹) : K) := by
    apply mul_left_cancel₀ a.ne_zero
    rw [mul_neg,Units.mul_inv]
    exact h
  refine ⟨a,?_⟩
  apply Subtype.ext
  rw [turn_matrix,Matrix.eta_fin_two z.val,u,v,b]
  rfl

theorem cell (h : z.val 1 0 ≠ 0) :
    ∃ x y : K, ∃ a : Kˣ, (std K).X x * z * (std K).X y = turn (std K) a := by
  refine ⟨-(z.val 0 0 / z.val 1 0),-(z.val 1 1 / z.val 1 0),off_diagonal ?_ ?_⟩
  · simp [Axis.X,Axis.upper,std,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,h]
  simp [Axis.X,Axis.upper,std,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  rw [mul_div_cancel₀ _ h,neg_add_cancel]

end AxisMap

end QIso.Supplement.SimplyLaced
