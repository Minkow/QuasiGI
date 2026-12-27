import Supplement.Panels.Order
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Paying for the permutation of the leaves

A field of order q and degree f leaves the ratio 5/2 between q²
and the number of semilinear labels. For at most four leaves the
paired factors in the factorial cost at most the square of 5/2.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Panels
open Subgroup Equiv Hexagon
universe u v
variable {I : Type u} {K : I → Type v} [∀ i, Field (K i)] {G : Type v} [Group G]

open Finset

theorem field_factor {q f : ℕ} (b : 2^f ≤ q) : 5 * ((q-1)*f) ≤ 2*q^2 := by
  by_cases h : 3 ≤ f
  · have t : 5*f ≤ 2*2^f := by
      clear b
      induction f, h using Nat.le_induction with
      | base => decide
      | succ n k ih => rw [pow_succ]; omega
    have u := Nat.mul_le_mul (Nat.sub_le q 1) (t.trans (Nat.mul_le_mul_left 2 b))
    rw [mul_left_comm]
    exact u.trans_eq (by ring)
  by_cases v : 2 ≤ f
  · have w := Nat.pow_le_pow_right (by decide : 0 < 2) v
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (w.trans b)
    rw [show f = 2 by omega,show 2^2+t-1 = 3+t by omega]
    nlinarith
  have y := Nat.one_le_pow f 2 (by decide)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (y.trans b)
  rw [Nat.add_sub_cancel_left]
  apply le_trans (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left t (show f ≤ 1 by omega)))
  nlinarith [sq_nonneg ((t : ℤ)*2-1)]

theorem leaf_factors {n : ℕ} (h : n ≤ 4) : n.factorial * 2^n ≤ 5^n := by
  let a (i : ℕ) := (i+1)*2
  have p : ∏ i ∈ range n, a i = n.factorial * 2^n := by
    simp only [a,prod_mul_distrib,prod_const,card_range,Nat.factorial_eq_prod_range_add_one]
  have b : ∏ i ∈ range n, (a i * a (n-1-i)) ≤ ∏ _i ∈ range n, (5:ℕ)^2 := by
    apply prod_le_prod'
    intro i k
    have t := mem_range.mp k
    let j := n-1-i
    have r : (i+1) + (j+1) ≤ 5 := by unfold j; omega
    change ((i+1)*2) * ((j+1)*2) ≤ _
    nlinarith [Nat.pow_le_pow_left r 2, sq_nonneg ((i : ℤ)-(j : ℤ))]
  rw [prod_mul_distrib,prod_range_reflect,p,prod_const,card_range,←pow_mul,mul_comm 2,
    pow_mul,←sq] at b
  by_contra! e
  exact (Nat.pow_lt_pow_left e (by decide : 2 ≠ 0)).not_ge b

theorem label_product [Fintype I] (q f : I → ℕ) {l : ℕ} (h : l ≤ 4)
    (m : l ≤ Fintype.card I) (b : ∀ i, 2 ^ f i ≤ q i) :
    l.factorial * (∏ i, (q i - 1) * f i) ≤ (∏ i, q i)^2 := by
  have a : l.factorial * 2^Fintype.card I ≤ 5^Fintype.card I := by
    obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le m
    rw [e,pow_add,pow_add,←mul_assoc]
    exact Nat.mul_le_mul (leaf_factors h) (Nat.pow_le_pow_left (by decide) t)
  have k : ∏ i, 5 * ((q i - 1) * f i) ≤ ∏ i, 2 * q i ^ 2 :=
    Finset.prod_le_prod' (fun i _ => field_factor (b i))
  conv_lhs at k => rw [prod_mul_distrib,prod_const,card_univ]
  conv_rhs at k => rw [prod_mul_distrib,prod_const,card_univ,prod_pow]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^Fintype.card I by positivity)
  rw [←mul_assoc,mul_comm _ l.factorial]
  exact (Nat.mul_le_mul_right _ a).trans k

namespace Frame.Permutes
variable {P : Frame I K G} {A : Subgroup (MulAut G)} (w : P.Permutes A)
  [∀ i, Finite (K i)] [Fintype I]

theorem by_factorial {l : ℕ} (h : l ≤ 4) (t : l ≤ Fintype.card I)
    (b₀ : w.action.ker.index ≤ l.factorial) (p : ℕ) [hp : Fact p.Prime]
    [∀ i, Algebra (ZMod p) (K i)] : Nat.card A ≤ (∏ i, Nat.card (K i))^2 := by
  let f (i : I) := Module.finrank (ZMod p) (K i)
  have b (i : I) : 2 ^ f i ≤ Nat.card (K i) := by
    have r := Module.natCard_eq_pow_finrank (K := ZMod p) (V := K i)
    rw [Nat.card_eq_fintype_card (α := ZMod p),ZMod.card] at r
    exact (Nat.pow_le_pow_left hp.out.two_le _).trans_eq r.symm
  rw [←w.action.ker.index_mul_card]
  exact (Nat.mul_le_mul b₀ (w.kernel_bound p)).trans
    (label_product (fun i => Nat.card (K i)) f h t b)

include w in
theorem square_bound (d : Diagram.Small P.adjacent) (p : ℕ) [Fact p.Prime]
    [∀ i, Algebra (ZMod p) (K i)] : Nat.card A ≤ (∏ i, Nat.card (K i))^2 := by
  have t : Nat.card (Diagram.Leaves P.adjacent) ≤ Fintype.card I := by
    rw [←Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  exact w.by_factorial d.few t (d.factorial w.preserves) p

end Frame.Permutes

end QIso.Supplement.Panels
