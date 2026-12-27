import Supplement.RootIntervals.Unit

/-!
# Two finite-order identities in rank one

The reflection has order dividing four. In characteristic
two the product of the two opposite unit elements has order
dividing three. A p-group image therefore identifies the
reflection with a specified element of the positive root.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open MulAction

namespace Axis
variable (A : Axis K G)

theorem fourth : A.s^4 = 1 := by
  have w : ((upper (1 : K) * lower (-1) * upper 1)^4 : SL(2,K)) = 1 := by
    apply Subtype.ext
    simp [upper,lower,pow_succ,_root_.Matrix.one_fin_two]
  exact (by simpa only [map_pow,map_mul,map_one] using congrArg A.j w :
    (A.j (upper 1) * A.j (lower (-1)) * A.j (upper 1))^4 = 1)

theorem third [CharP K 2] : (A.s*(A.X 1)⁻¹)^3 = 1 := by
  rw [s,reflection,mul_inv_cancel_right]
  unfold X Y
  rw [←map_mul,←map_pow]
  have w : (upper 1 * lower (-1) : SL(2,K))^3 = 1 := by
    apply Subtype.ext
    simp [upper,lower,pow_succ,CharTwo.neg_eq,CharTwo.add_self_eq_zero,_root_.Matrix.one_fin_two]
  rw [w,map_one]

end Axis

theorem p_image {p n : ℕ} {U : Subgroup G} (h : IsPGroup p U)
    (c : p.Coprime n) {x : G} (a : x ∈ U) (m : x^n = 1) : x = 1 := by
  have r : h.powEquiv c ⟨x,a⟩ = h.powEquiv c 1 := by
    rw [h.powEquiv_apply,h.powEquiv_apply,one_pow]
    exact Subtype.ext m
  exact congrArg Subtype.val ((h.powEquiv c).injective r)

variable [Algebra F K] {L : Edge F K} {C : Coroots L G}
namespace Coroots
variable (C : Coroots L G)

theorem turn_four (i : Bool) : (C.turn i)^4 = 1 := by
  cases i
  · exact C.right.fourth
  exact C.left.fourth

theorem turn_three [CharP F 2] (i : Bool) : (C.turn i * (C.unitRoot i)⁻¹)^3 = 1 := by
  letI := Gallery.extend_char F K 2
  cases i
  · exact C.right.third
  exact C.left.third

end Coroots

end QIso.Supplement.Hexagon
