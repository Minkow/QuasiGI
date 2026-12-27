import Supplement.Ree.Short
import Supplement.Ovoid.Simplicity

/-!
# A fixed-point-free square in the Ree torus

The kernel of the middle weight consists of signs. The negative
sign is not a square, while the high weight is injective.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Ree
open Equiv Perm Subgroup Ovoid
universe v
variable {K : Type v} [Field K] [CharP K 3]
variable (S : Twist K)

theorem middle_kernel {x : K} (e : middle S x = 1) : x = 1 ∨ x = -1 := by
  have d : S.σ (middle S x) = middle S x * x^2 := by
    rw [middle,map_mul,S.twice]
    ring
  rw [e,map_one,one_mul] at d
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rwa [one_pow,eq_comm])

theorem regular_square [Finite K] : S.chart.RegularSquare := by
  obtain ⟨x,n,k,t⟩ := outside S 1
  let b := Units.mk0 x n
  have i : x^2 ≠ 1 := fun h => (sq_eq_sq_iff_eq_or_eq_neg.mp
    (show x^2 = (1 : K)^2 by rwa [one_pow])).elim k t
  have j : middle S (x^2) ≠ 1 := fun h => (middle_kernel S h).elim i (no_root S)
  have l : high S (x^2) ≠ 1 := fun h => i (high_injective S (by rwa [high_one]))
  refine ⟨b,fun p e => ?_⟩
  rw [chart_stretch,Units.val_pow_eq_pow_val,Units.val_mk0] at e
  apply Prod.ext
  · by_contra z
    exact i (mul_right_cancel₀ z (by rw [one_mul]; exact congrArg Prod.fst e))
  apply Prod.ext
  · by_contra z
    exact j (mul_right_cancel₀ z (by rw [one_mul]; exact congrArg (fun q => q.2.1) e))
  · by_contra z
    exact l (mul_right_cancel₀ z (by rw [one_mul]; exact congrArg (fun q => q.2.2) e))

end QIso.Supplement.Ree
