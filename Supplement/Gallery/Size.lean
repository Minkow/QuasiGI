import Supplement.Gallery.Intersection

/-!
# The order of the positive subgroup divides the six root orders

Extend a gallery by two successive simple reflections. At length
six the intersection is trivial. Each pair of steps contributes
one factor of each field size.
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

theorem two_steps (j : ℕ) (h : j+2 ≤ 6) :
    Nat.card (D.overlap (C.word true j)) ∣
      Nat.card (D.overlap (C.word true (j+2))) * (Nat.card K * Nat.card F) := by
  have a := D.step_dvd (D.ascent false j (by omega))
  have b := D.step_dvd (D.ascent true (j+1) (by omega))
  change Nat.card (D.overlap (C.word true j)) ∣
    Nat.card (D.overlap (C.word false (j+1))) * Nat.card (C.pos false) at a
  change Nat.card (D.overlap (C.word false (j+1))) ∣
    Nat.card (D.overlap (C.word true (j+2))) * Nat.card (C.pos true) at b
  rw [C.pos_size] at a b
  rw [←mul_assoc]
  exact a.trans (mul_dvd_mul b dvd_rfl)

theorem along (n : ℕ) (h : 2*n ≤ 6) :
    Nat.card D.U ∣ Nat.card (D.overlap (C.word true (2*n))) * (Nat.card K * Nat.card F)^n := by
  induction n with
  | zero => simp [overlap]
  | succ n ih =>
    rw [Nat.mul_succ] at h ⊢
    rw [pow_succ',←mul_assoc]
    exact (ih (by omega)).trans (mul_dvd_mul (D.two_steps _ h) dvd_rfl)

theorem divides : Nat.card D.U ∣ (Nat.card K * Nat.card F)^3 := by
  have h := D.along 3 (by decide)
  have e : D.overlap (C.word true (2*3)) = ⊥ := D.disjoint
  rwa [card_eq_one.mpr e,one_mul] at h

variable [Finite F] [Finite K]

theorem size : Nat.card D.U ≤ (Nat.card K * Nat.card F)^3 :=
  Nat.le_of_dvd (pow_pos (Nat.mul_pos Nat.card_pos Nat.card_pos) _) D.divides

end Gallery

end QIso.Supplement.Hexagon
