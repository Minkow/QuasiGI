import Supplement.WittAction.Fixed

/-!
# How a normalizer changes on restriction

The ratio of two normalizer orders determines the index
modulo the Sylow prime. For the prime eleven, the residual
factor after division by the prime is five or ten.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

theorem quotient_residue {p v n u i : ℕ} (hp : 0 < p)
    (a : v = p*n) (b : i * (p*u) = v) (e : i ≡ 1 [MOD p]) : u ≡ n [MOD p] := by
  have h : i*u = n :=
    Nat.eq_of_mul_eq_mul_left hp (by rw [←mul_assoc,mul_comm p i,mul_assoc,b,a])
  have k := e.mul_right u
  rwa [h,one_mul,Nat.ModEq.comm] at k

theorem index_ratio {p m : ℕ} [Fact p.Prime] [Finite G] (K : Subgroup G)
    (P : Sylow p G) (Q : Sylow p K)
    (h : Nat.card P.toSubgroup.normalizer = m * Nat.card Q.toSubgroup.normalizer) :
    K.index ≡ m [MOD p] := by
  have e : P.toSubgroup.normalizer.index * m = K.index * Q.toSubgroup.normalizer.index := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Q.toSubgroup.normalizer))
    rw [mul_assoc,←h,P.toSubgroup.normalizer.index_mul_card,mul_assoc,
      Q.toSubgroup.normalizer.index_mul_card,K.index_mul_card]
  have s := (residue P).mul_right m
  rw [one_mul,e] at s
  have t := ((residue Q).mul_left K.index).symm.trans s
  rwa [mul_one] at t

theorem order_eleven {u i n : ℕ} (a : 1 ≤ u) (b : u ≤ 2)
    (d : 11*u ∣ n) (e : n ∣ 11*u*20) (f : i*n ≡ 11*u*5 [MOD 121])
    (h : i ≡ 1 [MOD 11]) : n = 11*u*5 := by
  obtain ⟨v,rfl⟩ := d
  have k : v ∣ 20 := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 11*u) e
  have z : i*v ≡ 5 [MOD 11] := by
    have r : (11*u)*(i*v) ≡ (11*u)*5 [MOD 121] := by
      rw [mul_left_comm]
      exact f
    rcases show u=1 ∨ u=2 by omega with rfl|rfl <;> unfold Nat.ModEq at * <;> omega
  have r := (h.mul_right v).symm.trans z
  rw [one_mul] at r
  obtain ⟨w,g⟩ := k
  have j := r.mul_right w
  rw [←g] at j
  have l : 4 ≤ w := by unfold Nat.ModEq at j; omega
  have m := Nat.mul_le_mul_left v l
  rw [←g] at m
  unfold Nat.ModEq at r
  rw [show v=5 by omega]

end QIso.Supplement.Witt
