import Supplement.SmallWitt.LongCycle
import Supplement.SmallWitt.Eight

/-!
# An eleven-cycle and any element of order eight generate

Retention of the normalizer gives index one modulo eleven.
The orders 55 and eight reduce the index to a divisor of
eighteen.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

namespace Eleven
variable (D : Eleven G X) [Finite X]
include D
variable [Finite G] [FaithfulSMul G X]

theorem order_eight_full {K : Subgroup G} (u : 11 ∣ Nat.card K)
    (v : 8 ∣ Nat.card K) : K = ⊤ := by
  obtain ⟨b,e⟩ := retain_eleven (by rw [D.size]; decide : Nat.card X ≤ 12)
    (by rw [D.order]; decide : Nat.card G ≡ 55 [MOD 121]) ((by decide : 2 ∣ 8).trans v) u
  obtain ⟨k,m⟩ : 440 ∣ Nat.card K := Nat.lcm_dvd b v
  have w := K.index_mul_card
  rw [D.order,m,mul_left_comm] at w
  have r : K.index * k = 18 := by omega
  have n := e.mul_right k
  rw [r,one_mul] at n
  have l := Nat.mul_le_mul_left K.index (by unfold Nat.ModEq at n; omega : 7 ≤ k)
  rw [r] at l
  apply index_eq_one.mp
  unfold Nat.ModEq at e
  omega

theorem generate {x y : G} (v : orderOf x = 11) (w : orderOf y = 8) : closure {x,y} = ⊤ := by
  apply D.order_eight_full
  · rw [←v]
    exact Subgroup.orderOf_dvd_natCard _ (subset_closure (Or.inl rfl))
  rw [←w]
  exact Subgroup.orderOf_dvd_natCard _ (subset_closure (Or.inr rfl))

/-- The sign kernel has index dividing two, so the subgroup criterion still applies. -/
theorem signed : Signed G X := by
  intro _ _ g
  let f := Perm.sign.comp (toPermHom G X)
  have e : f.ker.index ∣ 2 := by
    rw [index_ker,←Fintype.card_units_int,←Nat.card_eq_fintype_card]
    exact f.range.card_subgroup_dvd_card
  have q : 3960 ∣ Nat.card f.ker := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    rw [show 2*3960 = 7920 by decide,←D.order,←f.ker.index_mul_card]
    exact mul_dvd_mul e dvd_rfl
  have h : f.ker = ⊤ := D.order_eight_full ((by decide : 11 ∣ 3960).trans q)
    ((by decide : 8 ∣ 3960).trans q)
  exact MonoidHom.mem_ker.mp (show g ∈ f.ker by rw [h]; trivial)

theorem pair : ∃ x y : G, closure {x,y} = ⊤ := by
  obtain ⟨x,u⟩ := exists_prime_orderOf_dvd_card' (G := G) 11 (by rw [D.order]; decide)
  obtain ⟨y,w⟩ := D.eight D.signed
  exact ⟨x,y,D.generate u w⟩

end Eleven

end QIso.Supplement.Witt
