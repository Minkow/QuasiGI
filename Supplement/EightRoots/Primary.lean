import Supplement.EightRoots.Collect

/-!
# Counting the positive subgroup before independence

Each pair of consecutive roots contributes at most the cube
of the field order. Induction simultaneously gives the defining
characteristic for every initial segment.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F} {P : Link S G}

namespace Link.Intervals
variable (D : P.Intervals)
include D
variable [Finite G] [Finite F]

theorem segment_power (i : Bool) {n : ℕ} (h : n ≤ 8) :
    IsPGroup 2 (P.segment i n) := by
  induction n generalizing i with
  | zero =>
    rw [P.empty_segment]
    exact IsPGroup.of_card (n := 0) (by rw [pow_zero,card_bot])
  | succ n ih =>
    rw [P.split]
    exact (P.pos_power i).to_sup_of_normal_right'
      ((ih (!i) (by omega)).map (MulAut.conj (P.turn i)).toMonoidHom) (D.normal i (by omega))

theorem primary : IsPGroup 2 P.U := D.segment_power true le_rfl

theorem opposite_power : IsPGroup 2 P.V :=
  D.primary.map (MulAut.conj P.long).toMonoidHom

theorem count {n : ℕ} (h : 2*n ≤ 8) :
    Nat.card (P.segment true (2*n)) ≤ (Nat.card F * Nat.card F^2)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ] at h ⊢
    have u := D.step_bound true (by omega : 2*n+1 ≤ 7)
    have b := D.step_bound false (by omega : 2*n ≤ 7)
    simp only [P.pos_size,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at u b
    rw [pow_succ',mul_assoc]
    exact u.trans (Nat.mul_le_mul_left _ (b.trans (Nat.mul_le_mul_left _ (ih (by omega)))))

theorem upper : Nat.card P.U ≤ Nat.card F ^ 12 := by
  have m := D.count (by decide : 2*4 ≤ 8)
  rw [←pow_succ',←pow_mul] at m
  exact m

end Link.Intervals

end QIso.Supplement.Octagon
