import Supplement.LongCycle.Odd

/-!
# Recovering the group order from the multiplier

Divide the Sylow normalizer order by 23. The resulting divisor
of 11 times the multiplier is congruent to minus one modulo 23.
Only the multiplier two is possible.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

theorem recover_index {m n i u : ℕ} (a : m ∣ 32) (b : u ∣ 11)
    (p : i ≡ 1 [MOD 23]) (q : n ≡ 22 [MOD 23]) (e : i*(m*u) = n) :
    m = 2 ∧ u = 11 := by
  have k := p.mul_right (m*u)
  rw [e,one_mul] at k
  have v := k.symm.trans q
  have l := Nat.le_of_dvd (by decide) a
  unfold Nat.ModEq at v
  rcases (by decide : Nat.Prime 11).eq_one_or_self_of_dvd _ b with rfl|rfl
  · rw [show m = 22 by omega] at a
    omega
  by_cases t : m ≤ 22
  · exact ⟨by omega,rfl⟩
  rw [show m = 25 by omega] at a
  omega

variable [Finite X] [Finite G] [FaithfulSMul G X]

theorem recover (s : Nat.card X ≤ 24) (d : EvenAction G X)
    {n m : ℕ} (q : n ≡ 22 [MOD 23]) (a : m ∣ 32)
    (e : m * Nat.card G = 23*n) (P : Sylow 23 G) :
    m = 2 ∧ Nat.card P.toSubgroup.normalizer = 253 := by
  have v : 23 ∣ Nat.card G := by
    have b : 23 ∣ m * Nat.card G := by rw [e]; exact dvd_mul_right _ _
    exact ((by decide : Nat.Prime 23).dvd_or_dvd b).resolve_left
      (fun h => (by decide : ¬23 ∣ 32) (h.trans a))
  have h : ¬ 23^2 ∣ Nat.card G := by
    intro l
    have z := dvd_trans l (dvd_of_mul_left_eq m e)
    have w := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 23)
      (show 23*23 ∣ 23*n from z)
    unfold Nat.ModEq at q
    omega
  have c := once P v h
  have r := odd_bound s c d
  have j := card_dvd_of_le P.toSubgroup.le_normalizer
  rw [c] at j
  obtain ⟨u,t⟩ := j
  rw [t] at r ⊢
  have b : u ∣ 11 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 23) r
  have l : P.toSubgroup.normalizer.index * (m*u) = n := by
    rw [←P.toSubgroup.normalizer.index_mul_card,t] at e
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 23)
    rw [←e]
    ac_rfl
  obtain ⟨x,y⟩ := recover_index a b (residue P) q l
  exact ⟨x,by rw [y]⟩

end QIso.Supplement.Witt
