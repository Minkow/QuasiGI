import Supplement.RootIntervals.Factor

/-!
# The element at parameter one

Every nonidentity element of a simple root group is a torus
conjugate of this element. The rank-one reflection is a product
of two copies of it and one copy of its conjugate.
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
namespace Coroots
variable (C : Coroots L G)

def unitRoot : Bool → G
  | true => C.left.X 1
  | false => C.right.X 1

theorem unit_mem (i : Bool) : C.unitRoot i ∈ C.root i 0 := by
  cases i
  · exact C.right.X_mem _
  exact C.left.X_mem _

theorem move_unit (i : Bool) :
    C.turn i = C.unitRoot i * MulAut.conj (C.turn i) (C.unitRoot i) * C.unitRoot i := by
  have word {E : Type v} [Field E] (A : Axis E G) :
      A.s = A.X 1 * MulAut.conj A.s (A.X 1) * A.X 1 := by
    rw [MulAut.conj_apply,Axis.s,A.reflect,mul_inv_cancel_right]
    rfl
  cases i
  · exact word C.right
  exact word C.left

theorem torus_unit [Finite F] [Finite K] (i : Bool) {x : G}
    (m : x ∈ C.root i 0) (h : x ≠ 1) :
    ∃ t ∈ C.t.range, MulAut.conj t (C.unitRoot i) = x := by
  cases i
  · obtain ⟨a,rfl⟩ := m
    have n : a ≠ 0 := fun e => h (e ▸ C.right.zero)
    let b : Kˣ × Fˣ := (1,Units.mk0 a n)
    refine ⟨C.t (L.coordinates.symm b),⟨_,rfl⟩,?_⟩
    change MulAut.conj (C.t (L.coordinates.symm b)) (C.right.X 1) = C.right.X a
    rw [C.right_weight,show L.weights (L.coordinates.symm b) = b from L.coordinates.apply_symm_apply b,
      mul_one]
    rfl
  obtain ⟨a,rfl⟩ := m
  have n : a ≠ 0 := fun e => h (e ▸ C.left.zero)
  let b : Kˣ × Fˣ := (Units.mk0 a n,1)
  refine ⟨C.t (L.coordinates.symm b),⟨_,rfl⟩,?_⟩
  change MulAut.conj (C.t (L.coordinates.symm b)) (C.left.X 1) = C.left.X a
  rw [C.left_weight,show L.weights (L.coordinates.symm b) = b from L.coordinates.apply_symm_apply b,
    mul_one]
  rfl

end Coroots

namespace Relations
variable (R : Relations C) [Finite G]
include R

theorem away (i : Bool) {j : ℕ} (h : j < 5) : C.root i j ≤ C.tail (!i) 1 := by
  rw [R.reverse i (by omega : j < 6)]
  exact C.in_tail (by omega) (by omega)

theorem initial [Finite F] [Finite K] (i : Bool) {x : G} (a : x ∈ C.tail i 1)
    (b : MulAut.conj (C.turn i) x ∈ C.tail (!i) 1) : x ∈ C.tail i 2 := by
  obtain ⟨y,u,z,v,e⟩ := R.collect i (by decide : 1 < 6) a
  have k := move_intro (C.turn i) v
  rw [R.undo] at k
  have m := R.shorter i 1 (move_intro (C.turn i) u)
  rw [←e,map_mul] at b
  have t := R.first_unique (ringChar F) (!i) (((C.tail (!i) 1).mul_mem_cancel_left m).mp b) k
  have q : z = 1 := (MulAut.conj (C.turn i)).injective (t.trans (map_one _).symm)
  rwa [←e,q,mul_one]

end Relations

end QIso.Supplement.Hexagon
