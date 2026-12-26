import Supplement.Primitive.Estimates

/-!
# Converting classical order and degree bounds

For dimension at least five the binary estimate gives
log₂ d ≥ n - 1/4. This pays for the graph automorphism even
in the case of the smallest field.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index
open Primitive
variable {a d n q : ℕ}

theorem compare_powers {r k s t : ℕ} (hr : 0 < r) (hs : 0 < s)
    (e : 2^k ≤ d^r) (c : a^s ≤ 2^t) (h : t*r*r ≤ s*(r+k)*k) (v : 0 < a) :
    lg a ≤ budget d := by
  have m := floor_bits e
  have n := monotone (pow_pos v _) c
  rw [lg_pow] at m
  rw [lg_pow,lg_pow,show lg 2 = 1 by simp [lg],mul_one] at n
  have b : (t:ℝ)*r*r ≤ s*(r+k)*k := by exact_mod_cast h
  have x : (0:ℝ) < r := by exact_mod_cast hr
  have y : (0:ℝ) < s := by exact_mod_cast hs
  have w := mul_le_mul (add_le_add_right m (r:ℝ)) m
    (by positivity) (by linarith [show (0:ℝ) ≤ k by positivity])
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < s*r*r by positivity)
  unfold budget
  linarith [mul_le_mul_of_nonneg_right n (show 0 ≤ (r:ℝ)*r by positivity),
    mul_le_mul_of_nonneg_left w y.le]

theorem ten_log (e : 120 ≤ d) (c : a ≤ 3 * 2^53) (v : 0 < a) :
    lg a ≤ budget d :=
  compare_powers (r := 32) (s := 32) (k := 221) (t := 1747) (by decide) (by decide)
    (le_trans (by decide : 2^221 ≤ 120^32) (Nat.pow_le_pow_left e _))
    ((Nat.pow_le_pow_left c _).trans (by
      rw [mul_pow,←pow_mul,show 1747 = 51+53*32 from rfl,pow_add]
      exact Nat.mul_le_mul_right _ (by decide))) (by decide) v

theorem seven_log (e : 72 ≤ d) (c : a^2 ≤ 2^87) (v : 0 < a) : lg a ≤ budget d :=
  compare_powers (r := 8) (k := 49) (by decide) (by decide)
    (le_trans (by decide : 2^49 ≤ 72^8) (Nat.pow_le_pow_left e _)) c (by decide) v

theorem mixed_log (p : 3 ≤ q) (h : n = 8 ∨ (n = 7 ∧ 4 ≤ q))
    (u : 8*q^(n-3) ≤ 9*d) (c : a^2 ≤ q^(n*(n+1)+4)) (v : 0 < a) :
    lg a ≤ budget d := by
  have r := monotone (pow_pos v _) c
  have pos : 0 < 8*q^(n-3) := by positivity
  have dp : 0 < d := by omega
  have b := monotone pos u
  have e := monotone (by decide : 0 < 9^4) (by decide : 9^4 ≤ 2^13)
  rw [lg_pow,lg_pow,show lg 2 = 1 by simp [lg]] at e
  rw [lg_pow,lg_pow] at r
  rw [lg_mul (by decide) (by positivity),lg_mul (by decide) dp,lg_pow,
    show lg 8 = 3 by rw [show 8 = (2:ℕ)^3 by decide,lg_pow,show lg 2 = 1 by simp [lg]]; norm_num] at b
  push_cast at e
  unfold budget
  rcases h with rfl|⟨rfl,h⟩
  · have t := floor_bits (n := q^2) (k := 3)
      ((show 2^3 ≤ 3^2 by decide).trans (Nat.pow_le_pow_left p _))
    rw [lg_pow] at t
    norm_num at r b t
    have m : (29:ℝ)/4 ≤ lg d := by linarith
    linarith [mul_le_mul_of_nonneg_right m (show 0 ≤ lg d by linarith)]
  have t := floor_bits (n := q) (k := 2) h
  norm_num at r b t
  have m : (31:ℝ)/4 ≤ lg d := by linarith
  linarith [mul_le_mul_of_nonneg_right m (show 0 ≤ lg d by linarith)]

theorem polar_log (h : 9 ≤ n) (p : 2 ≤ q) (room : 11 ≤ n ∨ 3 ≤ q) (u : 15*q^(n-3) ≤ 16*d)
    (c : a^2 ≤ q^(n*(n+1)+4)) (v : 0 < a) : lg a ≤ budget d := by
  have z := one_bit p
  have b : (9:ℝ) ≤ n := by exact_mod_cast h
  have r := monotone (pow_pos v _) c
  rw [lg_pow,lg_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_add] at r
  push_cast at r
  have k := floor_bits (n := 15^8) (k := 31) (by decide)
  rw [lg_pow] at k
  have pos : 0 < 15*q^(n-3) := by positivity
  have dp : 0 < d := by omega
  have t := monotone pos u
  rw [lg_mul (by decide) (by positivity),lg_mul (by decide) dp,lg_pow,
    Nat.cast_sub (by omega : 3 ≤ n)] at t
  have scale : lg 16 = 4 := by
    rw [show (16:ℕ) = 2^4 by decide,lg_pow,show lg 2 = 1 by simp [lg]]
    norm_num
  rw [scale] at t
  push_cast at t k
  have lo : (8*(n:ℝ)-25)*lg q ≤ 8*lg d := by linarith
  have x := mul_le_mul_of_nonneg_left z (show 0 ≤ 8*(n:ℝ)-25 by linarith)
  have w := mul_le_mul lo (le_refl (8*(1+lg d))) (by linarith) (by linarith)
  have s : 32*((n:ℝ)*(n+1)+4) ≤ (8*n-25)*(8*(1+lg d)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (show 8+(8*(n:ℝ)-25)*lg q ≤ 8*(1+lg d)
      by linarith) (show 0 ≤ 8*(n:ℝ)-25 by linarith))
    rcases room with hi|q3
    · have l : (11:ℝ) ≤ n := by exact_mod_cast hi
      apply le_trans (b := (8*(n:ℝ)-25)*(8*n-17))
      · nlinarith [mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ 2*(n:ℝ)-1 by linarith)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have t3 := floor_bits (n := q^2) (k := 3)
      ((show 2^3 ≤ 3^2 by decide).trans (Nat.pow_le_pow_left q3 _))
    rw [lg_pow] at t3
    push_cast at t3
    have y := mul_le_mul_of_nonneg_left t3 (show 0 ≤ 8*(n:ℝ)-25 by linarith)
    apply le_trans (b := (8*(n:ℝ)-25)*(12*n-30))
    · nlinarith [mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ (n:ℝ) by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  unfold budget
  linarith [mul_le_mul_of_nonneg_right s (by linarith : 0 ≤ lg q)]

theorem linear_log (h : 4 < n) (p : 3 ≤ q) (u : q^(n-1) ≤ d)
    (c : a ≤ 2*q^(n^2)) (v : 0 < a) : lg a ≤ budget d := by
  have b : (5:ℝ) ≤ n := by exact_mod_cast h
  have z : 3 ≤ 2*lg q := by
    have t := floor_bits (n := q^2) (k := 3)
      ((show 2^3 ≤ 3^2 by decide).trans (Nat.pow_le_pow_left p _))
    simpa [lg_pow] using t
  have t := power_cost (by omega) u
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at t
  have r := monotone v c
  rw [lg_mul (by decide) (pow_pos (by omega) _),lg_pow,show lg 2 = 1 by simp [lg]] at r
  push_cast at r
  have s : 2*((n:ℝ)^2+2) ≤ (n-1)*(3*n-1) := by nlinarith
  have k := mul_le_mul_of_nonneg_left z (show 0 ≤ (n:ℝ)-1 by linarith)
  have w := mul_le_mul t (show 3*(n:ℝ)-1 ≤ 2*(1+lg d) by linarith)
    (by linarith) (by nlinarith)
  unfold budget
  linarith [mul_le_mul_of_nonneg_right s (by linarith : 0 ≤ lg q)]

theorem binary_margin (h : 4 < n) (u : 2*(2^(n-1)-1) ≤ d) :
    4*(n:ℝ)-1 ≤ 4*lg d := by
  have p : 16 ≤ 2^(n-1) := (show 16 ≤ 2^4 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have k : 7*2^(n-1) ≤ 2^2*d := by omega
  have z := floor_bits (n := 7^4) (k := 11) (by decide)
  rw [lg_pow] at z
  have t := monotone (by positivity) k
  have dp : 0 < d := by omega
  rw [lg_mul (by decide) (by positivity),lg_mul (by positivity) dp,lg_pow,lg_pow,
    show lg 2 = 1 by simp [lg],Nat.cast_sub (by omega : 1 ≤ n)] at t
  push_cast at t z
  linarith

theorem binary_log (h : 4 < n) (u : 2*(2^(n-1)-1) ≤ d)
    (c : a ≤ 2*2^(n^2)) (v : 0 < a) : lg a ≤ budget d := by
  have b : (5:ℝ) ≤ n := by exact_mod_cast h
  have r := monotone v c
  rw [lg_mul (by decide) (by positivity),lg_pow,show lg 2 = 1 by simp [lg]] at r
  push_cast at r
  have t := binary_margin h u
  unfold budget
  nlinarith [mul_self_le_mul_self (by linarith) t]

end QIso.Supplement.Index
