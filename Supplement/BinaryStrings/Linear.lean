import Supplement.BinaryStrings.Permute

/-!
# The coefficient of a linear transfer

The two interchanges travel in opposite directions. The
inverse character on the starting upper root cancels the
inversion in the turn, so both output coefficients are t.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open CentralCoordinates
open Node ShortPair Multiplicative
variable {F G : Type v} [Field F] [Group G] {P : Frame F F G}
namespace Data
variable (T : Data P) (s : Split P) [CharP F 2] [Finite F] [Finite G] [IsSimpleGroup G]
include s

theorem upper_string :
    StringPair (axes P).C (T.U (ShortPair.right .last)) (T.U (ShortPair.right .middle)) := by
  exact T.single s.weights 2
    ⟨ShortPair.y _,ShortPair.y _,rfl,Or.inl ⟨rfl,rfl⟩,rfl⟩

theorem lower_string :
    StringPair (axes P).C (T.U (ShortPair.left .middle)) (T.U (ShortPair.left .last)) := by
  exact T.single s.weights 2
    ⟨ShortPair.x _,ShortPair.x _,rfl,Or.inr ⟨rfl,rfl⟩,rfl⟩

end Data

namespace Data.Family
variable {T : Data P} (r : T.Family) (s : Split P)
  [CharP F 2] [Finite F] [Finite G] [IsSimpleGroup G]

theorem linear_y (t x : F) :
    ⁅(axes P).C.X t,root ((r.coords s).y .last) x⁆ =
    root ((r.coords s).y .middle) (t*x) := by
  by_cases e : t = 0
  · rw [e,Hexagon.Axis.zero,commutatorElement_one_left,zero_mul]
    exact (map_one _).symm
  let a := Units.mk0 t e
  have u := (T.upper_string s).value a (r.y_mem s .last x)
  have h := r.step_y s (i := .last) (j := .middle) (b := C) rfl (t*x)
  rw [show (a:F) = t from rfl] at u
  rw [←u,Pin.reverse,map_mul,MulAut.mul_apply,←h,r.last_y,r.last_y]
  have k : MulAut.conj ((axes P).C.scale a⁻¹) (r.companion x) = r.companion (t*x) := by
    exact (r.high_C s a⁻¹ x).trans (by rw [inv_inv]; rfl)
  rw [k]
  rfl

theorem linear_x (t x : F) :
    ⁅(axes P).C.X t,root ((r.coords s).x .middle) x⁆ =
    root ((r.coords s).x .last) (t*x) := by
  by_cases e : t = 0
  · rw [e,Hexagon.Axis.zero,commutatorElement_one_left,zero_mul]
    exact (map_one _).symm
  let a := Units.mk0 t e
  have u := (T.lower_string s).value a (r.x_mem s .middle x)
  have h := step_back (R := (axes P).C)
    (r.step_x s (i := .last) (j := .middle) (b := C) rfl x)
  rw [show (a:F) = t from rfl] at u
  rw [←u,Pin.turn,map_mul,MulAut.mul_apply,h,r.last_x,r.last_x]
  exact low_C s a x

end Data.Family

end QIso.Supplement.TwoLengths
