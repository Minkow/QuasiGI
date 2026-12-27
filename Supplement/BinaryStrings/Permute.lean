import Supplement.BinaryStrings.Array
import Supplement.CentralCoordinates.Permutation

/-!
# Both adjacent interchanges preserve the coordinates

The simple reflections interchange the two adjacent
coordinates in each sign. On the remaining coordinate the
orthogonal short groups commute in characteristic two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Equiv
open CentralCoordinates
open Node ShortPair Multiplicative
variable {F G : Type v} [Field F] [Group G] {P : Frame F F G}
namespace Data.Family
variable {T : Data P} (r : T.Family) (s : Split P)
  [CharP F 2] [Finite F] [Finite G] [IsSimpleGroup G]

theorem step_x {i j : Slot} {b : Node} (e : word j = b :: word i) (x : F) :
    MulAut.conj (P.axis b).s (root ((r.coords s).x i) x) = root ((r.coords s).x j) x := by
  change MulAut.conj _ (low P i x) = low P j x
  rw [low,low,e,RootSystem.cons,map_mul,MulAut.mul_apply]

theorem step_y {i j : Slot} {b : Node} (e : word j = b :: word i) (x : F) :
    MulAut.conj (P.axis b).s (root ((r.coords s).y i) x) = root ((r.coords s).y j) x := by
  change MulAut.conj _ (r.high (fun t => t^2) i x) = r.high (fun t => t^2) j x
  rw [high,high,e,RootSystem.cons,map_mul,MulAut.mul_apply]

omit [Finite G] [IsSimpleGroup G] [Finite F] in
theorem step_back {R : Hexagon.Axis F G} {x y : G} (e : MulAut.conj R.s x = y) :
    MulAut.conj R.s y = x := by
  rw [←e,←MulAut.mul_apply,←map_mul,reflection_square,map_one]
  rfl

theorem swapC : (r.coords s).Carries (swap .last .middle) (P.axis C).s := by
  have k : word .middle = C :: word .last := rfl
  refine ⟨fun x => (T.simple_center (i := C) rfl (r.mem x)).mul_inv_cancel,?_,?_⟩
  · intro i u
    cases i
    · exact r.step_y s k u
    · exact step_back (R := (axes P).C) (r.step_y s k u)
    exact T.still (ShortPair.y .first).pos rfl (T.C_first_high s) (r.y_mem s .first u)
  intro i u
  cases i
  · exact r.step_x s k u
  · exact step_back (R := (axes P).C) (r.step_x s k u)
  exact T.still (ShortPair.x .first).pos rfl (T.C_first_low s) (r.x_mem s .first u)

theorem swapD : (r.coords s).Carries (swap .middle .first) (P.axis D).s := by
  have k : word .first = D :: word .middle := rfl
  refine ⟨fun x => (T.simple_center (i := D) rfl (r.mem x)).mul_inv_cancel,?_,?_⟩
  · intro i u
    cases i
    · exact T.still V.plus_layer.pos rfl (T.D_last_high s) (r.y_mem s .last u)
    · exact r.step_y s k u
    exact step_back (R := (axes P).D) (r.step_y s k u)
  intro i u
  cases i
  · exact T.still V.minus_layer.pos rfl (T.D_last_low s) (r.x_mem s .last u)
  · exact r.step_x s k u
  exact step_back (R := (axes P).D) (r.step_x s k u)

end Data.Family

end QIso.Supplement.TwoLengths
