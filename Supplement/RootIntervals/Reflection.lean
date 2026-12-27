import Supplement.RootIntervals.Unit

/-!
# A rank-one identity eliminates a possible commutator term

Write s for the first reflection, b for the unit root and z
for the reflection of y in the fifth group. When b centralizes
z, the rank-one word puts the reflected commutator in the tail
omitting the last root. The original commutator therefore has
zero second coordinate.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open MulAction

theorem reflected_commutator {b s y : G} (e : s = b * MulAut.conj s b * b)
    (h : Commute b (MulAut.conj s y)) :
    MulAut.conj s ⁅b,y⁆ * MulAut.conj s y =
      MulAut.conj b⁻¹ (MulAut.conj s (MulAut.conj s y)) := by
  have f : MulAut.conj s (MulAut.conj s y) =
      MulAut.conj b (MulAut.conj s (MulAut.conj b y)) := by
    calc
      _ = MulAut.conj (b * MulAut.conj s b * b) (MulAut.conj s y) :=
        congrArg (fun g => MulAut.conj g (MulAut.conj s y)) e
      _ = _ := by
        rw [map_mul,map_mul,MulAut.mul_apply,MulAut.mul_apply,
          show MulAut.conj b (MulAut.conj s y) = MulAut.conj s y from h.mul_inv_cancel]
        simp only [MulAut.conj_apply]
        group
  rw [f,←MulAut.mul_apply,←map_mul MulAut.conj,inv_mul_cancel,map_one,MulAut.one_apply,←map_mul,
    commutatorElement_def,inv_mul_cancel_right]
  rfl

variable [Algebra F K] {L : Edge F K} {C : Coroots L G}
namespace Relations
variable (R : Relations C) [Finite G]
include R
variable [Finite K] [Finite F]

theorem reflected (i : Bool) (h : CommuteSubgroups (C.root i 0) (C.root i 2))
    {y : G} (m : y ∈ C.root i 4) :
    ⁅C.unitRoot i,y⁆ ∈ C.tail i 2 := by
  have v : MulAut.conj (C.turn i) y ∈ C.root i 2 := by
    have v := move_intro (C.turn i) m
    rw [R.left_turn i (by decide : 0 < 4) (by decide)] at v
    exact v
  have u : MulAut.conj (C.turn i) (MulAut.conj (C.turn i) y) ∈ C.tail (!i) 1 := by
    have u := move_intro (C.turn i) v
    rw [R.left_turn i (by decide : 0 < 2) (by decide)] at u
    exact R.away i (by decide : 4 < 5) u
  have k := C.unit_mem i
  have l := R.internal i (by decide : 0 < 4) (by decide)
  apply R.initial i ((C.within i (by decide : 4 ≤ 6)) (commutator_le.mp l _ k _ m))
  apply ((C.tail (!i) 1).mul_mem_cancel_right (R.away i (by decide : 2 < 5) v)).mp
  rw [reflected_commutator (C.move_unit i) (h _ k _ v)]
  have a := R.away i (by decide : 0 < 5) k
  exact (C.tail (!i) 1).mul_mem ((C.tail (!i) 1).mul_mem ((C.tail (!i) 1).inv_mem a) u)
    ((C.tail (!i) 1).inv_mem ((C.tail (!i) 1).inv_mem a))

end Relations

end QIso.Supplement.Hexagon
