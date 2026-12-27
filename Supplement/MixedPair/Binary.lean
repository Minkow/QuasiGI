import Supplement.MixedPair.Edge

/-!
# The two orders on a binary axis

The upper root element is an involution. Its product with the
turn has cube one. The signed root relations prove both facts
internally.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.MixedPair
open Hexagon Subgroup SimplyLaced
universe v
variable {F K G : Type v} [Field F] [Field K] [Group G]

namespace Binary
variable [Subsingleton Kˣ] (R : Axis K G)

theorem unique {x : K} (n : x ≠ 0) : x = 1 :=
  congrArg Units.val (Subsingleton.elim (Units.mk0 x n) 1)

theorem whole {H : Subgroup G} (h : R.X 1 ∈ H) : R.pos ≤ H := by
  rintro _ ⟨x,rfl⟩
  by_cases e : x = 0
  · rw [e,R.zero]
    exact H.one_mem
  rwa [unique e]

theorem only {x : G} (h : x ∈ R.pos) (n : x ≠ 1) : x = R.X 1 := by
  obtain ⟨u,rfl⟩ := h
  exact congrArg R.X (unique (fun e => n ((congrArg R.X e).trans R.zero)))

theorem turn_two : R.s * R.s = 1 := by
  rw [R.s_square,Subsingleton.elim (-1 : Kˣ) 1,Weight.scale_one]

theorem turn_inv : R.s⁻¹ = R.s := (inv_eq_of_mul_eq_one_right (turn_two R))

theorem x_two : R.X 1 * R.X 1 = 1 := by
  have h : (-1 : K) = 1 := unique (neg_ne_zero.mpr one_ne_zero)
  rw [←R.plus]
  have t : (1 : K)+1 = 0 := (eq_neg_iff_add_eq_zero.mp h.symm)
  rw [t,R.zero]

theorem cube : (R.X 1 * R.s)^3 = 1 := by
  have e : R.s * R.X 1 = R.Y (-1) * R.s := R.reflect 1
  have u : (R.X 1 * R.s)^2 = R.X 1 * R.Y (-1) := by
    rw [sq,←mul_assoc,mul_assoc (R.X 1),e,mul_assoc,mul_assoc,turn_two,mul_one]
  rw [pow_succ,u,←mul_assoc]
  exact turn_two R

end Binary

end QIso.Supplement.MixedPair
