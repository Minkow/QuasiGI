import Supplement.Fork.Scale

/-!
# One rank-one reflection for each nonzero parameter
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe v
variable {K G : Type v} [Field K] [Group G]

namespace Pin
variable (R : Axis K G) (a : Kˣ)

def turn := R.scale a * R.s

theorem turn_one : turn R 1 = R.s := by rw [turn,Weight.scale_one,one_mul]

theorem word : turn R a = R.X a * R.Y (-(↑(a⁻¹) : K)) * R.X a :=
  (Weight.monomial R a).symm

theorem reverse : turn R a = R.s * R.scale a⁻¹ := by
  have h := (Weight.diagonal R a⁻¹).through
  rw [inv_pow,inv_inv,pow_two,Weight.scale_mul,Weight.scale_inv,mul_assoc,mul_inv_cancel,
    mul_one,MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at h
  rw [Weight.scale_inv]
  exact h.symm

theorem swap :
    R.X a * turn R a = turn R a * R.Y (-(↑(a⁻¹) : K)) := by
  unfold turn Axis.s Axis.reflection Axis.X Axis.Y Axis.scale
  simp only [←map_mul]
  apply congrArg R.j
  apply Subtype.ext
  simp [Axis.upper,Axis.lower]

theorem subtract {x y : G} : MulAut.conj x y = ⁅x,y⁆ * y := by
  rw [commutatorElement_def,inv_mul_cancel_right,MulAut.conj_apply]

theorem switched {g : G} (h : Commute (R.Y (-(↑(a⁻¹) : K))) g) :
    Commute (R.X a) (MulAut.conj (turn R a) g) := by
  have m := h.map (MulAut.conj (turn R a))
  rw [MulAut.conj_apply,←swap,mul_inv_cancel_right] at m
  exact m

theorem component {g : G} (h : Commute (R.Y (-(↑(a⁻¹) : K))) g)
    (m : Commute ⁅R.X a,g⁆ g) :
    MulAut.conj (turn R a) g =
      (⁅R.Y (-(↑(a⁻¹) : K)),⁅R.X a,g⁆⁆ * g) * ⁅R.X a,g⁆ := by
  have e := switched R a h
  apply (MulAut.conj (R.X a)).injective
  conv_lhs =>
    rw [MulAut.conj_apply,e.mul_inv_cancel,word,map_mul,MulAut.mul_apply,
      map_mul,MulAut.mul_apply,subtract (x := R.X a) (y := g),map_mul,
      subtract (x := R.Y _) (y := ⁅R.X a,g⁆),MulAut.conj_apply (R.Y _) g,
      h.mul_inv_cancel,mul_assoc,m.eq,←mul_assoc]

end Pin

end QIso.Supplement.SimplyLaced
