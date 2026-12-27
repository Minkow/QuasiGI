import Supplement.TwoLengths.Lattice
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators

/-!
# Four integral squares summing to two

There are six choices of a two-element support and two signs
on each supported coordinate. Decoding proves the injection
without generating a list of vectors.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

namespace TwoSquares
open Finset

def UnitShell (v : Node → ℤ) : Prop := ∑ i, (v i)^2 = 2

theorem component {v : Node → ℤ} (h : UnitShell v) (i : Node) : -1 ≤ v i ∧ v i ≤ 1 := by
  have b : (v i)^2 ≤ 2 :=
    (single_le_sum (f := fun j => (v j)^2) (fun j _ => sq_nonneg _) (mem_univ i)).trans_eq h
  constructor
  · by_contra k
    have t : v i ≤ -2 := by omega
    nlinarith
  by_contra k
  have t : 2 ≤ v i := by omega
  nlinarith

def support (v : Node → ℤ) := univ.filter fun i => v i ≠ 0

theorem inside {v : Node → ℤ} {i : Node} : i ∈ support v ↔ v i ≠ 0 := by simp [support]

theorem two {v : Node → ℤ} (h : UnitShell v) : (support v).card = 2 := by
  have b : (∑ i ∈ support v, (v i)^2) = 2 := by
    refine Eq.trans (sum_subset (filter_subset _ _) ?_) h
    intro i _ n
    rw [not_iff_not.mpr inside] at n
    rw [not_not.mp n]
    norm_num
  have e : (∑ i ∈ support v, (v i)^2) = ∑ _i ∈ support v, (1:ℤ) := by
    apply sum_congr rfl
    intro i m
    have k := inside.mp m
    have t := component h i
    rcases (show v i = 1 ∨ v i = -1 by omega) with a|a <;> norm_num [a]
  rw [e,sum_const,nsmul_eq_mul,mul_one] at b
  exact_mod_cast b

abbrev Pair := ↥((univ : Finset Node).powersetCard 2)
abbrev Code := Σ u : Pair, (↥u.val → Bool)

theorem size : Nat.card Code = 24 := by
  have b (u : Pair) : Fintype.card (↥u.val → Bool) = 4 := by
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,(mem_powersetCard.mp u.property).2]
    rfl
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp only [b,sum_const,card_univ,smul_eq_mul]
  unfold Pair
  have h := Node.card
  rw [Nat.card_eq_fintype_card] at h
  rw [Fintype.card_coe,card_powersetCard,card_univ,h]
  rfl

def encode (v : Node → ℤ) (h : UnitShell v) : Code :=
  ⟨⟨support v,mem_powersetCard.mpr ⟨subset_univ _,two h⟩⟩,fun i => decide (0 < v i)⟩

def decode (c : Code) (i : Node) : ℤ :=
  if m : i ∈ c.1.val then if c.2 ⟨i,m⟩ then 1 else -1 else 0

theorem recover (v : Node → ℤ) (h : UnitShell v) : decode (encode v h) = v := by
  funext i
  have k := component h i
  simp only [decode,encode,decide_eq_true_eq]
  split
  · next m =>
      have := inside.mp m
      split <;> omega
  next m =>
    exact (not_not.mp (mt inside.mpr m)).symm

end TwoSquares

end QIso.Supplement.TwoLengths
