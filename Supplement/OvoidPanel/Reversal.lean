import Supplement.Suzuki.Image
import Supplement.Gallery.Motion

/-!
# An affine factor and one opposite translation

On the chart, a nonidentity translation sends the origin away
from the two marked points. Reversing its inverse parameter gives
the correction on the right. The remaining element fixes infinity.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Ovoid Suzuki
universe u v w

variable {X A : Type v} [Zero X] [CommGroup A] (C : Ovoid X A)

theorem swap_inv : C.W⁻¹ = C.W := Subtype.ext C.flip_inv

theorem swap_sq : C.W * C.W = 1 := Subtype.ext C.flip_mul

theorem opposite_ne {p : X} (h : p ≠ 0) : C.opposite p ≠ 0 := by
  intro e
  apply h
  have t := C.shift_opposite p
  rwa [e,C.shift_zero] at t

theorem correct {p : X} (n : p ≠ 0) :
    ∃ q : X, (C.W * C.U p * MulAut.conj C.W (C.U q)).val none = none := by
  let y := C.opposite p
  have h : y ≠ 0 := opposite_ne C n
  refine ⟨C.reverse y,?_⟩
  rw [MulAut.conj_apply,swap_inv C]
  change (C.flip * C.root p * (C.flip * C.root (C.reverse y) * C.flip)) none = none
  simp only [Equiv.Perm.mul_apply,C.flip_top,C.root_apply,C.shift_zero,
    C.flip_apply (C.reverse_ne h),C.reverse_twice,y,C.shift_opposite,C.flip_zero]

theorem affine_factor (k : C.Pair) {p : X} (n : p ≠ 0) :
    ∃ q a r, C.W * C.U p = C.U q * C.D a * MulAut.conj C.W (C.U r) := by
  obtain ⟨y,h⟩ := correct C n
  obtain ⟨q,a,d⟩ := (C.action k).affine
    (g := C.W * C.U p * MulAut.conj C.W (C.U y)) h
  change C.U q * C.D a = _ at d
  exact ⟨q,a,C.opposite y,by rw [d,←C.U_inv,map_inv,mul_inv_cancel_right]⟩

end QIso.Supplement.Octagon
