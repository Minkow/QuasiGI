import Supplement.ShortPairs.Sides

/-!
# The vanishing polar form

Over a field of characteristic two the square is additive.
The middle coordinate therefore commutes with all lower
short parameters, and it too is additive.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node ShortPair Multiplicative
variable {F G : Type v} [Field F] [Group G] {P : Frame F F G}

theorem double_turn [CharP F 2] (R : Axis F G) (a : Fˣ) :
    Pin.turn R a * Pin.turn R a = 1 := by
  have h : (-1 : Fˣ) = 1 := Units.ext (CharTwo.neg_eq (1 : F))
  calc
    _ = R.s * R.scale a⁻¹ * (R.scale a * R.s) := by
      exact congrArg (· * Pin.turn R a) (Pin.reverse R a)
    _ = 1 := by
      rw [Weight.scale_inv,mul_assoc,inv_mul_cancel_left,R.s_square,h,Weight.scale_one]

theorem turn_pair [CharP F 2] (R : Axis F G) (a : Fˣ) (g : G) :
    MulAut.conj (Pin.turn R a) (MulAut.conj (Pin.turn R a) g) = g := by
  rw [←MulAut.mul_apply,←map_mul,double_turn,map_one]
  rfl

theorem reflection_square [CharP F 2] (R : Axis F G) : R.s * R.s = 1 := by
  simpa only [Pin.turn_one] using double_turn R 1

theorem reflection_inv [CharP F 2] (R : Axis F G) : R.s⁻¹ = R.s :=
  inv_eq_of_mul_eq_one_right (reflection_square R)

namespace Data.Family
variable {T : Data P} (r : T.Family)

def companion (t : F) := r.part (fun x => x^2) t

theorem root_product (t : F) :
    ⁅(direction P).X t,r.d 1⁆ = r.companion t * r.line (ofAdd (t^2)) :=
  r.formula _ _

variable (s : Split P) [CharP F 2] [Finite F] [Finite G] [IsSimpleGroup G]
include s

theorem companion_mem (t : F) : r.companion t ∈ T.U V.shortPlus :=
  r.part_mem (Coefficient.split s) 2 t

theorem companion_add (t u : F) : r.companion (t+u) = r.companion t * r.companion u := by
  rw [add_comm]
  exact (r.separate (Coefficient.split s) 2 u t).1

theorem companion_commute (t u : F) : Commute ((direction P).X t) (r.companion u) := by
  apply commutatorElement_eq_one_iff_commute.mp
  rw [companion,r.cross (Coefficient.split s) 2,CharTwo.add_sq,add_sub_cancel_right,
    sub_self,show ofAdd (0:F) = 1 from rfl,map_one]

theorem companion_inv (t : F) : (r.companion t)⁻¹ = r.companion t := by
  apply inv_eq_of_mul_eq_one_right
  rw [←r.companion_add s,CharTwo.add_self_eq_zero]
  have e := r.root_product 0
  rw [Axis.zero,commutatorElement_one_left,zero_pow (by decide : 2 ≠ 0),
    show ofAdd (0:F) = 1 from rfl,map_one,mul_one] at e
  exact e.symm

theorem product_reverse (t : F) :
    ⁅r.d 1,(direction P).X t⁆ = r.companion t * r.line (ofAdd (t^2)) := by
  have h : (r.line (ofAdd (t^2)))⁻¹ = r.line (ofAdd (t^2)) := by
    rw [←map_inv]
    exact congrArg r.line (congrArg ofAdd (CharTwo.neg_eq (t^2)))
  rw [←commutatorElement_inv,r.root_product,mul_inv_rev,r.companion_inv s,h]
  exact (StringLaw.quiet (T.central V.plus_layer.pos) (r.mem _) (r.companion_mem s t)).eq

end Data.Family

end QIso.Supplement.TwoLengths
