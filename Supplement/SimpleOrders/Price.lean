import Supplement.SimpleOrders.Components
import Quasigroup.MarotiConclusion

/-!
# Only a linear price is needed for a primitive component

The r images cost at most 16 log m together, where m is the
permutation degree. The top group costs at most m/2. The small
degrees and the other product actions are handled separately.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SimpleOrders
open Factors Diagonal Overlap Subgroup Equiv Finset Primitive
universe u

variable {n d r : ℕ}

theorem five_logs (l : 25 ≤ n) : 5*lg n ≤ n := by
  let k := Nat.log 2 n
  have a : 2^k ≤ n := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have h : 5 * (k + 1) ≤ n := by
    by_cases p : k ≤ 4
    · omega
    by_cases b : k = 5
    · rw [b] at a ⊢
      exact (by decide : 5*(5+1) ≤ 2^5).trans a
    have q := (Maroti.squares l a).1
    have k6 : 6 ≤ k := by omega
    nlinarith
  have m := monotone (by omega : 0 < n)
    (show n ≤ 2^(k+1) from (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le)
  rw [lg_pow,show lg 2 = 1 by simp [lg],mul_one] at m
  have v : 5 * ((k+1:ℕ):ℝ) ≤ n := by exact_mod_cast h
  linarith

theorem product_price {b : ℝ} (l : 25 ≤ n) (k : 5 ≤ d)
    (vol : d^r ≤ n) (h : b ≤ 16*lg d) :
    (r:ℝ)*(r-1)/2 + r*b ≤ 4*((n:ℝ)-1) := by
  have t := (Maroti.squares l
    ((Nat.pow_le_pow_left (by omega : 2 ≤ d) r).trans vol)).1
  have sq : (r:ℝ)^2 ≤ n := by exact_mod_cast t
  have p := power_cost (by omega : 0 < d) vol
  have many : (25:ℝ) ≤ n := by exact_mod_cast l
  have rp := Nat.cast_nonneg (α := ℝ) r
  linarith [mul_le_mul_of_nonneg_left h rp,five_logs l]

theorem original {b : ℝ} (l : 25 ≤ n) (h : b ≤ budget n) : b ≤ 4*((n:ℝ)-1) := by
  have h' := h.trans (Maroti.polylog l)
  have p : (25:ℝ) ≤ n := by exact_mod_cast l
  linarith

open MulAction Soluble
variable {G X T : Type u} [Group G] [Group T] [MulAction G X] {M : Subgroup G} [M.Normal]
  {q : M →* T} {x : X}

theorem nonalternating (D : Rows q x) [Nontrivial X] [Finite G] [IsSimpleGroup T] [Finite T]
    [IsPretransitive M X] (cost : Local.{u}) (prim : IsPreprimitive G X)
    (faith : Function.Injective (Soluble.conjugate M)) (high : 25 ≤ Nat.card X)
    (large : Nat.card X < Nat.card M) (small : viewed q x ≠ ⊤)
    (na : ∀ l, ¬ Factors.Alternating T l) :
    bits G ≤ 4*((Nat.card X:ℝ)-1) := by
  obtain ⟨i,b⟩ := D.order faith
  obtain ⟨B,_,w,s,e⟩ := D.component prim large small i
  have d := coset_degree _ D.na w
  rcases cost T D.na na _ (D.inner_mem i) B w with v|v
  · exact original high ((count b).trans (pay_component D.pos high d s e v))
  exact (count b).trans (product_price high d s v)

end QIso.Supplement.SimpleOrders
