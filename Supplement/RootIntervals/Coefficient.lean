import Supplement.RootIntervals.Middle

/-!
# Recovering the coefficient at the unit parameter

For y in the fifth root group put z = s y s⁻¹. The commutator
of the unit root with y already belongs to the third group.
The rank-one identity determines it modulo the fifth group.
The two groups are disjoint.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open MulAction

variable [Algebra F K] {L : Edge F K} {C : Coroots L G}
namespace Relations
variable (R : Relations C) [Finite G]
include R
variable [Finite K] [Finite F]

theorem coefficient (i : Bool) (h : CommuteSubgroups (C.root i 0) (C.root i 2))
    {y : G} (m : y ∈ C.root i 4) :
    ⁅C.unitRoot i,y⁆ = MulAut.conj (C.turn i) y := by
  let s := MulAut.conj (C.turn i)
  let b := C.unitRoot i
  let v := ⁅b,y⁆
  let z := s y
  let w := s z
  have k := C.unit_mem i
  have u := R.middle i h
  have z0 : z ∈ C.root i 2 := by
    have l := move_intro (C.turn i) m
    rw [R.left_turn i (by decide : 0 < 4) (by decide)] at l
    exact l
  have v0 : v ∈ C.root i 2 := commutator_le.mp u _ k _ m
  have transfer : ∀ t ∈ C.root i 2, s t ∈ C.root i 4 := by
    intro t q
    have l := move_intro (C.turn i) q
    rw [R.left_turn i (by decide : 0 < 2) (by decide)] at l
    exact l
  have w0 : w ∈ C.root i 4 := transfer z z0
  have d : w⁻¹*s v ∈ C.root i 4 := (C.root i 4).mul_mem
    ((C.root i 4).inv_mem w0) (transfer v v0)
  have f : s v * z = MulAut.conj b⁻¹ w :=
    reflected_commutator (C.move_unit i) (h _ k _ z0)
  have r : w⁻¹*s v ∈ C.root i 2 := by
    apply ((C.root i 2).mul_mem_cancel_right z0).mp
    rw [mul_assoc,f]
    rw [Subgroup.commutator_comm] at u
    have a := commutator_le.mp u _ ((C.root i 4).inv_mem w0) _ ((C.root i 0).inv_mem k)
    simpa only [MulAut.conj_apply,commutatorElement_def,inv_inv,mul_assoc] using a
  have t := R.unique i 2 r (C.in_tail (by decide : 3 ≤ 4) (by decide) d)
  exact s.injective (inv_mul_eq_one.mp t).symm

end Relations

end QIso.Supplement.Hexagon
