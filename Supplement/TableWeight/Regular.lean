import Supplement.TableWeight.Permutation

/-!
# Regular normal subgroups and the small degrees

The elementary regular-subgroup estimate is already sufficient at
degree seven. Below seven use the factorial bound.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.TableWeight
open Factors Primitive
universe u
variable {n k : ℕ}

private theorem extra_steps (hn : 3 ≤ n) {m : ℕ} (h : n ≤ m) :
    n.factorial * 4^(m-n) ≤ m.factorial := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m h ih =>
    rw [Nat.factorial_succ,show m+1-n = m-n+1 by omega,pow_succ,←mul_assoc]
    exact (Nat.mul_le_mul ih (show 4 ≤ m+1 by omega)).trans_eq (mul_comm _ _)

theorem tiny (lo : 2 ≤ n) (hi : n ≤ 6) : n.factorial ≤ 4^(n-1) := by
  by_cases hm : 3 ≤ n
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < 4^(6-n) by positivity)
    rw [←pow_add,show n-1+(6-n) = 5 by omega]
    exact (extra_steps hm hi).trans (by decide)
  have e : n = 2 := by omega
  rw [e]
  decide

private theorem dyadic (h : 4 ≤ k) : (k+1)^2 + 2 ≤ 2*2^k := by
  induction k, h using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [pow_succ 2]
    nlinarith

theorem regular_cost (seven : 7 ≤ n) :
    lg (n ^ (1 + Nat.log 2 n)) ≤ 2 * ((n:ℝ)-1) := by
  have p : 0 < n := by omega
  have b : 0 ≤ lg n := Real.logb_nonneg (by norm_num) (by exact_mod_cast p)
  rw [lg_pow]
  push_cast
  let k := Nat.log 2 n
  have kl : (k:ℝ) ≤ lg n := by
    simpa only [lg,Nat.cast_ofNat] using Real.natLog_le_logb n 2
  change (1 + (k:ℝ)) * lg n ≤ _
  by_cases low : n ≤ 8
  · have a : lg n ≤ 3 := (monotone p low).trans_eq (by
      rw [show 8 = 2^3 by decide,lg_pow,show lg 2 = 1 by simp [lg]]; norm_num)
    have t : (7:ℝ) ≤ n := by exact_mod_cast seven
    exact (mul_le_mul (by linarith : 1 + (k:ℝ) ≤ 4) a b (by norm_num)).trans (by linarith)
  have s : (k+1)^2+2 ≤ 2*n := by
    by_cases z : 4 ≤ k
    · exact (dyadic z).trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 p.ne'))
    have c := Nat.pow_le_pow_left (show k+1 ≤ 4 by omega) 2
    omega
  have w : ((k:ℝ)+1)^2 + 2 ≤ 2*n := by exact_mod_cast s
  have h := monotone p (show n ≤ 2^(k+1) from
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le)
  rw [lg_pow,show lg 2 = 1 by simp [lg],mul_one] at h
  push_cast at h
  exact (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 1 + k)).trans (by linarith)

end QIso.Supplement.TableWeight
