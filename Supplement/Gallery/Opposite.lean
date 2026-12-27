import Supplement.Gallery.Data

/-!
# The reverse gallery

Reversing a word and retracing it gives an element of the torus.
The braid relation identifies the two representatives at length
six modulo the torus. Thus the longest element swaps the two
unipotent subgroups.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup MulAction
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
variable [Algebra F K] {L : Edge F K} {C : Coroots L G}

namespace Gallery
variable (D : Gallery C) [Finite G]

include D in
theorem turn_back (i : Bool) {t : G} (m : t ∈ C.t.range) :
    C.turn i * t * C.turn i ∈ C.t.range := by
  have b := (mem_normalizer_iff.mp (C.turn_normal i) t).mp m
  simpa only [←mul_assoc,inv_mul_cancel_right] using C.t.range.mul_mem b (D.turn_square i)

include D in
theorem retrace (n : ℕ) {t : G} (m : t ∈ C.t.range) :
    (C.turn true * C.turn false)^n * t * (C.turn false * C.turn true)^n ∈ C.t.range := by
  induction n generalizing t with
  | zero => simpa using m
  | succ n ih =>
    rw [pow_succ,pow_succ' (C.turn false * C.turn true)]
    simpa only [mul_assoc] using ih (D.turn_back true (D.turn_back false m))

include D in
theorem longest_square : C.longest * C.longest ∈ C.t.range := by
  have r : C.word false 6 = (C.turn false*C.turn true)^3 := by
    simp [Coroots.word,Coroots.turn,pow_succ,mul_assoc]
  have t : C.longest * C.word false 6 ∈ C.t.range := by
    rw [r,C.longest_eq]
    simpa [Coroots.turn] using D.retrace 3 (C.t.range.one_mem)
  simpa only [←mul_assoc,mul_inv_cancel_right] using C.t.range.mul_mem t D.braid

theorem exchange : move C.longest D.V = D.U := by
  rw [V,←move_mul]
  exact move_iff.mpr (D.torus D.longest_square)

theorem torus_opposite : C.t.range ≤ D.V.normalizer := by
  intro t m
  have n : C.longest ∈ C.t.range.normalizer := C.word_normal _ _
  have b := (mem_normalizer_iff''.mp n t).mp m
  apply move_iff.mp
  have y := move_iff.mpr (D.torus b)
  rw [V,←move_mul]
  simpa only [←move_mul,mul_assoc,mul_inv_cancel_left] using congrArg (move C.longest) y

omit [Finite G] in
theorem origin {x : G} (u : x ∈ D.U) (v : x ∈ D.V) : x = 1 :=
  mem_bot.mp ((le_of_eq D.disjoint) (show x ∈ D.U ⊓ D.V from ⟨u,v⟩))

end Gallery

end QIso.Supplement.Hexagon
