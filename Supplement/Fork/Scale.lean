import Supplement.Gallery.Root
import Supplement.Weyl.Reflection

/-!
# Rank-one diagonal calculations

An element acting by reciprocal weights on the two unipotent
groups centralizes every diagonal element. Its commutator with
the reflection gives the corresponding coroot.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe v
variable {K G : Type v} [Field K] [Group G]

structure Weight (R : Axis K G) (g : G) (c : Kˣ) : Prop where
  pos : ∀ x, MulAut.conj g (R.X x) = R.X (c*x)
  neg : ∀ y, MulAut.conj g (R.Y y) = R.Y (↑(c⁻¹)*y)

namespace Weight
variable (R : Axis K G)

theorem scale_one : R.scale 1 = 1 := by
  unfold Axis.scale
  rw [←map_one R.j]
  apply congrArg R.j
  apply Subtype.ext
  simp [Matrix.one_fin_two]

theorem scale_mul (a b : Kˣ) : R.scale (a*b) = R.scale a * R.scale b := by
  unfold Axis.scale
  rw [←map_mul]
  apply congrArg R.j
  apply Subtype.ext
  simp [mul_comm]

theorem scale_inv (a : Kˣ) : R.scale a⁻¹ = (R.scale a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [←scale_mul,inv_mul_cancel,scale_one])

theorem diagonal (a : Kˣ) : Weight R (R.scale a) (a^2) := by
  constructor
  · intro x
    rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul]
    unfold Axis.X Axis.scale
    rw [←map_mul,←map_mul]
    apply congrArg R.j
    apply Subtype.ext
    simp [Axis.upper,pow_two,mul_assoc,mul_comm]
  intro y
  rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul]
  unfold Axis.Y Axis.scale
  rw [←map_mul,←map_mul]
  apply congrArg R.j
  apply Subtype.ext
  simp [Axis.lower,pow_two,mul_comm,mul_left_comm]

theorem monomial (a : Kˣ) : R.word a (-(↑(a⁻¹) : K)) = R.scale a * R.s := by
  unfold Axis.word Axis.s Axis.reflection Axis.X Axis.Y Axis.scale
  simp only [←map_mul]
  apply congrArg R.j
  apply Subtype.ext
  simp [Axis.upper,Axis.lower]

variable {R} {g : G} {c : Kˣ} (w : Weight R g c)

include w

theorem image (a : Kˣ) :
    MulAut.conj g (R.scale a * R.s) = R.scale (c*a) * R.s := by
  rw [←monomial,←monomial,Axis.word,Axis.word,map_mul,map_mul,w.pos,w.neg,
    Units.val_mul,mul_inv_rev,Units.val_mul,mul_neg,mul_comm (↑(c⁻¹) : K)]

theorem image_s : MulAut.conj g R.s = R.scale c * R.s := by
  simpa only [scale_one,one_mul,mul_one] using w.image 1

theorem central (a : Kˣ) : MulAut.conj g (R.scale a) = R.scale a := by
  have e := w.image a
  rw [map_mul,w.image_s,←mul_assoc,mul_right_cancel_iff,mul_comm c a,scale_mul,
    mul_right_cancel_iff] at e
  exact e

theorem through : MulAut.conj R.s g = R.scale c⁻¹ * g := by
  have e := w.image_s
  rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul,mul_assoc] at e
  rw [MulAut.conj_apply,scale_inv,mul_inv_eq_iff_eq_mul,mul_assoc,e,
    inv_mul_cancel_left]

end Weight

end QIso.Supplement.SimplyLaced
