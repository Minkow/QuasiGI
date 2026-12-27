import Supplement.OrbitLabels.Route
import Quasigroup.FibreActionEntry
import Quasigroup.FibrePriceCount

/-!
# The unchanged fourth power of the scale

For n at least two the product of the bit length and the
tuple length is at most n to the tuple length, even when the
tuple is empty. This saves one power in the display bound.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.OrbitLabels
open Subgroup Equiv Consistency Glue Glue.Active
universe u
open FibreAction
variable {I G H : Type u} [Group G] [Group H] {T : I → Type u} [∀ i, Group (T i)]
  {π : H →* G}

open Clifford FibrePrice
variable {n : ℕ}

theorem length_bound (big : 2 ≤ n) (k : ℕ) : costLog n * k ≤ n^k := by
  have a : costLog n ≤ n := by
    apply Nat.succ_le_of_lt
    rw [Nat.log2_lt (by omega : n ≠ 0)]
    exact Nat.lt_two_pow_self
  cases k with
  | zero => simp
  | succ k =>
    rw [pow_succ']
    exact Nat.mul_le_mul a ((show k+1 ≤ 2^k from Nat.lt_two_pow_self).trans
      (Nat.pow_le_pow_left big k))

theorem width (big : 2 ≤ n) (k : ℕ) : maximum n k ≤ (scale n k)^4 := by
  let S := scale n k
  obtain ⟨(r : 6 ≤ S),x,_,_⟩ := basics big k
  have p : n ≤ S := by omega
  have h : n^k ≤ S := le_max_right _ _
  have v : costLog n*k*n ≤ S^2 :=
    (Nat.mul_le_mul ((length_bound big k).trans h) p).trans_eq (sq _).symm
  have q : costLog n*k*n+1 ≤ 2*S^2 := by
    have : 0 < S^2 := Nat.pow_pos (by omega)
    omega
  have e : (costLog n*k*n+1)*n^k ≤ 2*S^3 := (Nat.mul_le_mul q h).trans_eq (by ring)
  have a : n ≤ S^3 := p.trans (Nat.le_self_pow (by decide) _)
  have b : n^2 ≤ S^3 := (Nat.pow_le_pow_left p _).trans (Nat.pow_le_pow_right
    (by omega : 0 < S) (by decide))
  refine (Nat.add_le_add (Nat.add_le_add a b) e).trans ?_
  change S^3+S^3+2*S^3 ≤ S^4
  rw [show S^4 = S * S^3 from pow_succ' _ _]
  have := Nat.mul_le_mul_right (S^3) r
  omega

abbrev Grid (n k : ℕ) (I : Type u) [Fintype I] := Slots I (maximum n k)

theorem small (k : ℕ) (I : Type u) [Fintype I] (big : 2 ≤ n) :
    Nat.card (Grid n k I) ≤ (scale n k)^4 :=
  (places I _).trans (width big k)

end QIso.Supplement.OrbitLabels
