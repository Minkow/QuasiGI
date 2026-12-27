import Supplement.Gallery.Words

/-!
# Positive root data on six successive chambers

The input is local. At either end a positive element factors as
a part retained by the reflection and an element of the simple
root group. Along a reduced gallery the next simple root is
positive. The longest word interchanges disjoint halves. No
cardinality, Sylow or double-coset conclusion is assumed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup MulAction
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
variable [Algebra F K] {L : Edge F K} {C : Coroots L G}

structure Gallery (C : Coroots L G) where
  U : Subgroup G
  torus : C.t.range ≤ U.normalizer
  scales₁ : ∀ a, C.left.scale a ∈ C.t.range
  scales₂ : ∀ a, C.right.scale a ∈ C.t.range
  braid : (C.word false 6)⁻¹ * C.longest ∈ C.t.range
  disjoint : U ⊓ move C.longest U = ⊥
  ascent : ∀ (i : Bool) (j : ℕ), j < 6 → C.pos i ≤ move (C.word (!i) j) U
  strip : ∀ (i : Bool) (x : G), x ∈ U →
    ∃ v ∈ U, ∃ r ∈ C.pos i, v*r = x ∧ MulAut.conj (C.turn i) v ∈ U

namespace Gallery
variable (D : Gallery C)

def B := D.U ⊔ C.t.range
def V := move C.longest D.U

theorem roots (i : Bool) : C.pos i ≤ D.U := by
  simpa using D.ascent i 0 (by decide)

theorem u_le : D.U ≤ D.B := le_sup_left
theorem t_le : C.t.range ≤ D.B := le_sup_right

theorem b_norm : D.B ≤ D.U.normalizer := sup_le le_normalizer D.torus

theorem decomp {x : G} (h : x ∈ D.B) :
    ∃ u ∈ D.U, ∃ t ∈ C.t.range, u*t = x := by
  change x ∈ (↑(D.U ⊔ C.t.range) : Set G) at h
  rw [coe_mul_of_right_le_normalizer_left _ _ D.torus] at h
  exact Set.mem_mul.mp h

theorem reverse_decomp {x : G} (h : x ∈ D.B) :
    ∃ t ∈ C.t.range, ∃ u ∈ D.U, t*u = x := by
  change x ∈ (↑(D.U ⊔ C.t.range) : Set G) at h
  rw [sup_comm,coe_mul_of_left_le_normalizer_right _ _ D.torus] at h
  exact Set.mem_mul.mp h

include D in
theorem turn_square (i : Bool) : C.turn i * C.turn i ∈ C.t.range := by
  cases i
  · rw [Coroots.turn,Axis.s_square]
    exact D.scales₂ _
  rw [Coroots.turn,Axis.s_square]
  exact D.scales₁ _

theorem descent (i : Bool) {j : ℕ} (h : j < 6) : C.neg i ≤ move (C.word i (j+1)) D.U := by
  rw [C.step,move_mul,←C.swap]
  exact move_le _ (D.ascent i j h)

variable [Finite G]

theorem negatives (i : Bool) : C.neg i ≤ D.V := by
  rw [←C.opposite]
  exact move_le _ (D.roots i)

theorem signs (i : Bool) : D.U ⊓ C.neg i = ⊥ :=
  eq_bot_iff.mpr ((inf_le_inf_left _ (D.negatives i)).trans (le_of_eq D.disjoint))

omit [Finite G] in
theorem braid_move (i : Bool) : move (C.word i 6) D.U = D.V := by
  cases i
  · have b := move_iff.mpr (D.torus D.braid)
    rw [move_mul] at b
    rw [←b,←move_mul,mul_inv_cancel,move_one]
    rfl
  rfl

end Gallery

end QIso.Supplement.Hexagon
