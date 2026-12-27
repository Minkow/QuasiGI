import Supplement.PlaneAction.Transfer

/-!
# Eliminating the multiplier

The order-55 normalizer forces the multiplier to be two modulo
eleven. Its complementary divisor is four modulo eleven, leaving
only two or twenty-four. An odd normalizer at seven excludes the
latter by Sylow congruence.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {p q : ℕ} [Fact p.Prime] [Finite G]

theorem design_once (P : Sylow p G) {m : ℕ} (e : m * Nat.card G = 887040)
    (t : m ∣ 96) (a : p ∣ 887040) (b : ¬p^2 ∣ 887040) (c : ¬p ∣ 96) :
    Nat.card P = p := by
  apply once P
  · rw [←e] at a
    exact ((Fact.out : p.Prime).dvd_or_dvd a).resolve_left (fun u => c (u.trans t))
  exact fun u => b (u.trans (dvd_of_mul_left_eq m e))

omit [Fact p.Prime] [Finite G] in
theorem multiplier_two {m i : ℕ} (t : m ∣ 96) (h : i ≡ 1 [MOD 11])
    (e : m * (i*55) = 887040) : m = 2 ∨ m = 24 := by
  have r : i*m = 16128 := by rw [←mul_assoc,mul_comm m] at e; omega
  have c := h.mul_right m
  rw [r,one_mul] at c
  obtain ⟨u,w⟩ := t
  have d := c.mul_right u
  rw [←w] at d
  unfold Nat.ModEq at c d
  by_cases v : u = 4
  · rw [v] at w; omega
  have j := Nat.mul_le_mul_left m (by omega : 15 ≤ u)
  rw [←w] at j
  omega

theorem exclude_small (P : Sylow 7 G) (a : Nat.card P = 7)
    (h : Nat.card P.toSubgroup.normalizer ∣ 63) : Nat.card G ≠ 36960 := by
  intro e
  have t := card_dvd_of_le P.toSubgroup.le_normalizer
  rw [a] at t
  have u := P.toSubgroup.normalizer.card_subgroup_dvd_card
  rw [e] at u
  have d : Nat.card P.toSubgroup.normalizer ∣ 21 := Nat.dvd_gcd h u
  obtain ⟨k,w⟩ := t
  have f := P.toSubgroup.normalizer.index_mul_card
  rw [w,e] at f
  have l := quotient_residue (n := 5280) (by decide) (by decide) f (residue P)
  rw [w] at d
  have b := Nat.le_of_dvd (by decide) (Nat.dvd_of_mul_dvd_mul_left
    (by decide : 0 < 7) (show 7*k ∣ 7*3 from d))
  unfold Nat.ModEq at l
  rw [show k = 2 by omega] at d
  exact (by decide : ¬7 * 2 ∣ 21) d

end QIso.Supplement.Witt
