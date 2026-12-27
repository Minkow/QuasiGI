import Supplement.PlaneAction.Transfer

/-!
# Any two elements of orders seven and eleven generate

The subgroup need not be assumed transitive. Its index divides
384 and is one modulo 77.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

namespace Plane
variable (D : Plane G X)
include D
variable [Finite X]
variable [Finite G] [FaithfulSMul G X]

theorem full {K : Subgroup G} (a : 7 ∣ Nat.card K) (b : 11 ∣ Nat.card K) : K = ⊤ := by
  let P : Sylow 7 K := Classical.choice inferInstance
  let Q : Sylow 11 K := Classical.choice inferInstance
  let R : Sylow 7 G := Classical.choice inferInstance
  let T : Sylow 11 G := Classical.choice inferInstance
  obtain ⟨p,h⟩ := inherited P a (by rw [D.order]; decide) D.n7
  obtain ⟨q,l⟩ := inherited Q b (by rw [D.order]; decide) D.n11
  have c : Nat.card P.toSubgroup.normalizer = 21 :=
    unchanged P Q p (fun k => (by decide : ¬7 ∣ 55) (k.trans l)) h (by decide : Nat.Prime 3)
  have d : Nat.card Q.toSubgroup.normalizer = 55 :=
    unchanged Q P q (fun k => (by decide : ¬11 ∣ 21) (k.trans h)) l (by decide : Nat.Prime 5)
  obtain ⟨u,v⟩ := matched_normalizer K R P (D.n7 R) c
  obtain ⟨m,n⟩ := matched_normalizer K T Q (D.n11 T) d
  obtain ⟨w,j⟩ := Nat.lcm_dvd u m
  have f := K.index_mul_card
  rw [D.order,j,show Nat.lcm 21 55 = 1155 by decide,mul_left_comm] at f
  have r : K.index * w = 384 := by omega
  have y : K.index ≡ 1 [MOD 77] := by unfold Nat.ModEq at *; omega
  have x := y.mul_right w
  rw [r,one_mul] at x
  have z : 76 ≤ w := by unfold Nat.ModEq at x; omega
  have g := Nat.mul_le_mul_left K.index z
  rw [r] at g
  apply index_eq_one.mp
  unfold Nat.ModEq at y
  omega

theorem generate {x y : G} (a : orderOf x = 7) (b : orderOf y = 11) :
    closure {x,y} = ⊤ := by
  apply D.full
  · rw [←a]
    exact Subgroup.orderOf_dvd_natCard _ (subset_closure (Or.inl rfl))
  rw [←b]
  exact Subgroup.orderOf_dvd_natCard _ (subset_closure (Or.inr rfl))

theorem pair : ∃ x y : G, closure {x,y} = ⊤ := by
  obtain ⟨x,u⟩ := exists_prime_orderOf_dvd_card' (G := G) 7 (by rw [D.order]; decide)
  obtain ⟨y,v⟩ := exists_prime_orderOf_dvd_card' (G := G) 11 (by rw [D.order]; decide)
  exact ⟨x,y,D.generate u v⟩

end Plane

end QIso.Supplement.Witt
