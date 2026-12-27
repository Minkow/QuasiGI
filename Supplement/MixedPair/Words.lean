import Supplement.MixedPair.Link

/-!
# Two words in the binary rotation

Write p,q for the two turns, x for the last upper element,
w=pq and t=xq. The words (tw⁻¹)² and w(t⁻¹w⁻¹)²w⁻¹ retain
the two simple upper elements, each with the same central factor.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.MixedPair
open Hexagon Subgroup SimplyLaced
universe v
variable {F K G : Type v} [Field F] [Field K] [Group G]

open Binary
namespace Edge
variable [Subsingleton Kˣ] {R T : Axis K G} (e : Edge R T)

theorem square_word (R : Axis K G) (x : G) : (x*R.s)^2 = x * MulAut.conj R.s x := by
  rw [sq,MulAut.conj_apply,turn_inv]
  group

include e

theorem first_word :
    ((T.X 1*T.s)*(R.s*T.s)⁻¹)^2 = T.X 1 * ⁅R.X 1,T.X 1⁆ := by
  rw [mul_inv_rev,←mul_assoc,mul_inv_cancel_right,turn_inv,square_word,e.initial]

theorem reverse_step :
    MulAut.conj (R.s*T.s*R.s) (MulAut.conj T.s (T.X 1)) = R.X 1 := by
  rw [e.braid,←MulAut.mul_apply,←map_mul,mul_assoc (T.s*R.s),turn_two,mul_one,
    map_mul,MulAut.mul_apply,e.initial,←e.final,←MulAut.mul_apply,←map_mul,turn_two,map_one]
  rfl

theorem second_word :
    MulAut.conj (R.s*T.s) (((T.X 1*T.s)⁻¹*(R.s*T.s)⁻¹)^2) =
      ⁅R.X 1,T.X 1⁆ * R.X 1 := by
  have l : (T.X 1*T.s)⁻¹*(R.s*T.s)⁻¹ = MulAut.conj T.s (T.X 1) * R.s := by
    rw [mul_inv_rev,mul_inv_rev,turn_inv,turn_inv,inv_eq_of_mul_eq_one_right (x_two T),
      MulAut.conj_apply,turn_inv,←mul_assoc]
  rw [l,square_word,map_mul,←MulAut.mul_apply,←map_mul,←MulAut.mul_apply,←map_mul,
    mul_assoc R.s,turn_two,mul_one,e.initial,e.reverse_step]

end Edge

end QIso.Supplement.MixedPair
