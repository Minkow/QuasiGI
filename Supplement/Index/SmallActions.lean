import Supplement.Index.LowCost

/-!
# A uniform cost for small acting groups

The threshold is on the order of the actual faithful group. From
degree eleven up to twenty-four the cost for two copies suffices.
At smaller degrees use the factorial bound before taking logs.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.Index
open Primitive Factors
universe u v
variable {G : Type u} [Group G] [Finite G] {X : Type v} [Finite X]
  (ρ : G →* Equiv.Perm X) (k : Function.Injective ρ)
include k

theorem factorial_bits {m b : ℕ} (h : Nat.card X ≤ m) (a : m.factorial ≤ 2^b) :
    bits G ≤ (b : ℝ) := by
  have r := Nat.card_le_card_of_injective _ k
  rw [Nat.card_perm] at r
  have l := monotone Nat.card_pos (r.trans ((Nat.factorial_le h).trans a))
  rw [lg_pow,show lg 2 = 1 by simp [lg],mul_one] at l
  exact l

theorem up_to_ten (h : Nat.card X ≤ 10) : bits G ≤ 22 := by
  have e := factorial_bits ρ k (b := 22) h (by decide)
  norm_num at e
  exact e

theorem small_action (min : 5 ≤ Nat.card X) (s : bits G ≤ 26) :
    ComponentCost (Nat.card X) (bits G) := by
  by_cases t : Nat.card X ≤ 7
  · have e := factorial_bits ρ k (b := 13) t (by decide)
    have r := floor_bits (k := 9) (n := Nat.card X^4)
      ((show 2^9 ≤ 5^4 by decide).trans (Nat.pow_le_pow_left min _))
    rw [lg_pow] at r
    norm_num at e r
    exact small_cost min (at_most_six ρ k) (Or.inr (by linarith))
  constructor
  · intro h
    have r := floor_bits (k := 37) (n := Nat.card X^8)
      ((show 2^37 ≤ 25^8 by decide).trans (Nat.pow_le_pow_left h _))
    rw [lg_pow] at r
    norm_num at r
    unfold budget
    nlinarith [sq_nonneg (8*lg (Nat.card X)-37)]
  intro _
  rw [budget,lg_pow,Nat.cast_ofNat]
  by_cases n : Nat.card X ≤ 9
  · have e := factorial_bits ρ k (b := 19) n (by decide)
    have r := floor_bits (k := 3) (n := Nat.card X) (by omega)
    norm_num at e r
    nlinarith [sq_nonneg (lg (Nat.card X)-3)]
  by_cases z : Nat.card X ≤ 10
  · have e := up_to_ten ρ k z
    have r := floor_bits (k := 13) (n := Nat.card X^4)
      ((show 2^13 ≤ 10^4 by decide).trans (Nat.pow_le_pow_left (by omega) _))
    rw [lg_pow] at r
    norm_num at r
    nlinarith [sq_nonneg (4*lg (Nat.card X)-13)]
  have r := floor_bits (k := 17) (n := Nat.card X^5)
    ((show 2^17 ≤ 11^5 by decide).trans (Nat.pow_le_pow_left (by omega) _))
  rw [lg_pow] at r
  norm_num at r
  nlinarith [sq_nonneg (5*lg (Nat.card X)-17)]

end QIso.Supplement.Index
