import Supplement.Suzuki.Short
import Supplement.Ovoid.Simplicity

/-!
# Simplicity of the Suzuki model

The two torus weights are injective. A nonidentity
diagonal has no nonzero fixed point. All parameters are squares.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Suzuki
open Equiv Perm Subgroup
universe v
variable {K : Type v} [Field K] [CharP K 2]
variable (S : Twist K)

variable [Finite K]

theorem regular_square : S.chart.RegularSquare := by
  obtain ⟨a,d⟩ := unit_ne S
  obtain ⟨b,rfl⟩ := square_surjective S a
  refine ⟨b,fun p e => ?_⟩
  have k : (↑(b^2) : K) ≠ 1 := fun h => d (Units.ext h)
  have t : wt S (↑(b^2) : K) ≠ 1 := fun h => k (wt_injective S (by rwa [wt_one]))
  apply Prod.ext
  · by_contra n
    exact k (mul_right_cancel₀ n (by rw [one_mul]; exact congrArg Prod.fst e))
  · by_contra n
    exact t (mul_right_cancel₀ n (by rw [one_mul]; exact congrArg Prod.snd e))

theorem simple : IsSimpleGroup (group S) :=
  S.chart.simple (pair S) orders (short_eq S) (regular_square S)
    (S.chart.square_word (pair S) (square_surjective S))

end QIso.Supplement.Suzuki
