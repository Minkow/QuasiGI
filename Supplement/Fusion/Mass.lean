import Supplement.Fusion.Counts
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Counting a region with a common stabilizer

Compare the two stabilizer sums for a group and a proper subgroup H.
On a set where the stabilizer is exactly H, restriction gives the
largest possible stabilizer in H. The resulting excess is bounded by
the common number of moved points.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Fusion
open Subgroup MulAction
universe v w
variable {G U : Type v} [Group G] [Group U] {X : Type w}

variable [Finite G] [MulAction G X] {k m : ℕ}

theorem comparison (H S : Subgroup G) :
    Nat.card H * Nat.card S ≤ Nat.card G * Nat.card (S.subgroupOf H) := by
  have t : (S.subgroupOf H).index ≤ S.index := by
    rw [←relIndex_top_right S]
    exact relIndex_le_of_le_right le_top (S.subgroupOf ⊤).index_ne_zero_of_finite
  calc
    _ = Nat.card S * (Nat.card (S.subgroupOf H) * (S.subgroupOf H).index) := by
      rw [card_mul_index,mul_comm]
    _ ≤ Nat.card S * (Nat.card (S.subgroupOf H) * S.index) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ t)
    _ = _ := by rw [mul_left_comm,card_mul_index,mul_comm]

theorem cancel {q h t : ℕ} (d : h < q)
    (b : h * (q * k + m) + t * (h * (q-h)) ≤ q * (h*k + m)) : t*h ≤ m := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt d)
  apply Nat.le_of_add_le_add_left (a := h * (q * k + m))
  rw [mul_comm (q-h) (t*h),mul_assoc]
  apply b.trans_eq
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le d.le
  rw [Nat.add_sub_cancel_left]
  ring

theorem Counts.mass [Finite X] (a : Counts G X k m) {H : Subgroup G} (n : H ≠ ⊤)
    (O : Set X) (same : ∀ y ∈ O, stabilizer G y = H) :
    Nat.card O * Nat.card H ≤ m := by
  letI := Fintype.ofFinite X
  let q := Nat.card G
  let h := Nat.card H
  have d : h < q := lt_of_le_of_ne H.card_le_card_group (mt H.card_eq_iff_eq_top.mp n)
  have point (y : X) :
      h * Nat.card (stabilizer G y) + (if y ∈ O then h * (q-h) else 0) ≤
        q * Nat.card (stabilizer H y) := by
    by_cases t : y ∈ O
    · have l : stabilizer H y = ⊤ := top_unique (fun z _ =>
        (show z.val ∈ stabilizer G y from (same y t).ge z.property))
      rw [if_pos t,same y t,l,Subgroup.card_top]
      change h*h + h*(q-h) ≤ q*h
      rw [←mul_add,Nat.add_sub_of_le d.le,mul_comm]
    rw [if_neg t,add_zero]
    exact comparison H (stabilizer G y)
  have b := Finset.sum_le_sum (s := Finset.univ) (fun y _ => point y)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,a.sum,(a.subgroup H).sum,
    ←Finset.sum_filter,Finset.sum_const,smul_eq_mul] at b
  have e : Nat.card O = (Finset.univ.filter (fun y : X => y ∈ O)).card := by
    letI := Fintype.ofFinite O
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype (fun y : X => y ∈ O)
  rw [e]
  exact cancel d b

end QIso.Supplement.Fusion
