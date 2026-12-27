import Supplement.WittLetters.Outer

/-!
# A gap for faithful transitive degrees

The number of fixed points of a 23-subgroup in the second
action divides 22 whenever it is positive. In the interval
from 25 through 31 this leaves only 25, excluded by the order.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {J : Type v} [Group J] [Finite J] {Y : Type w}
  [MulAction J Y] [IsPretransitive J Y]

theorem fixed_divides (P : Sylow 23 J) (s : Nat.card P = 23)
    (n : Nat.card P.toSubgroup.normalizer ∣ 506)
    (h : 0 < Nat.card (Fix P.toSubgroup Y)) :
    Nat.card (Fix P.toSubgroup Y) ∣ 22 := by
  have t := fixed_index P Y (Set.nonempty_coe_sort.mp (Nat.card_pos_iff.mp h).1)
  rw [s] at t
  exact Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 23) (t.trans n)

theorem gap (Y : Type w) [MulAction J Y] [Finite Y]
    [IsPretransitive J Y] [FaithfulSMul J Y]
    (b : 23 ∣ Nat.card J) (d : Nat.card J ∣ 2*244823040)
    (m : ∀ H : Subgroup J, Nat.card H = 23 → Nat.card H.normalizer ∣ 506) :
    23 ≤ Nat.card Y ∧ (25 ≤ Nat.card Y → 32 ≤ Nat.card Y) := by
  let P : Sylow 23 J := Classical.choice inferInstance
  have s := once P b (fun h => (by decide : ¬23^2 ∣ 2*244823040) (h.trans d))
  obtain ⟨k,l,e,_⟩ := divisor Y s
  refine ⟨by omega,?_⟩
  intro a
  by_contra! t
  have u : 2 ≤ Nat.card (Fix P.toSubgroup Y) := by omega
  have r := fixed_divides (Y := Y) P s (m _ s) (by omega)
  have c : Nat.Coprime 11 (Nat.card (Fix P.toSubgroup Y)) :=
    (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 11)).mpr (by omega)
  have v : Nat.card (Fix P.toSubgroup Y) ∣ 2 := c.symm.dvd_of_dvd_mul_left r
  have z := Nat.le_of_dvd (by decide : 0 < 2) v
  have h : Nat.card Y = 25 := by omega
  obtain ⟨y⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card Y)).1
  have w := (stabilizer J y).index_dvd_card
  rw [index_stabilizer_of_transitive,h] at w
  exact (by decide : ¬25 ∣ 2*244823040) (w.trans d)

end QIso.Supplement.Witt
