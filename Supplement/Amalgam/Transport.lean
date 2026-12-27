import Supplement.Amalgam.Sides

/-!
# A map of ordered opposite groups transports a reflection to a turn
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe v
variable {K G : Type v} [Field K] [Group G]

namespace Pin
variable (R : Axis K G)

theorem transported_between {L : Type v} [Field L] (S : Axis L G) {g : G} (p : move g R.pos = S.pos)
    (n : move g R.negRoot = S.negRoot) :
    ∃ a : Lˣ, g * R.s = turn S a * g := by
  have u := move_intro g (R.X_mem 1)
  have v := move_intro g (R.Y_mem (-1))
  rw [p] at u
  rw [n] at v
  obtain ⟨x,hx⟩ := u
  obtain ⟨y,hy⟩ := v
  change S.X x = MulAut.conj g (R.X 1) at hx
  change S.Y y = MulAut.conj g (R.Y (-1)) at hy
  have k : x ≠ 0 := by
    intro b
    rw [b,S.zero] at hx
    exact one_ne_zero (R.inj ((MulAut.conj g).injective (hx.symm.trans
      (by rw [R.zero,map_one]))))
  have w : MulAut.conj g R.s = S.word x y := by
    unfold Axis.s Axis.reflection Axis.word
    rw [map_mul,map_mul,hx,hy]
  have e := congrArg (MulAut.conj g) (R.reflect 1)
  change MulAut.conj g (R.s * R.X 1) = MulAut.conj g (R.Y (-1) * R.s) at e
  rw [map_mul,map_mul,w,←hx,←hy] at e
  let a := Units.mk0 x k
  have t : y = -(↑(a⁻¹) : L) := by
    apply mul_left_cancel₀ a.ne_zero
    rw [mul_neg,Units.mul_inv]
    exact S.parameter k e
  rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul,t] at w
  exact ⟨a,by rw [word]; exact w⟩

theorem transported (S : Axis K G) {g : G} (p : move g R.pos = S.pos)
    (n : move g R.negRoot = S.negRoot) :
    ∃ a : Kˣ, g * R.s = turn S a * g :=
  transported_between R S p n

end Pin

end QIso.Supplement.SimplyLaced
