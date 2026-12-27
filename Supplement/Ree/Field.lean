import Supplement.RootAction.Frobenius
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Torus weights for the Ree group in characteristic three

We use Ree–Tits Moufang sets of type ²G₂ over fields of
order greater than nine, with
the full field in each of the three root coordinates. A
scalar fixed by the Tits automorphism lies in the prime field.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Ree
universe v
variable {K : Type v} [Field K] [CharP K 3]

structure Twist (K : Type v) [Field K] [CharP K 3] where
  σ : K ≃+* K
  twice : ∀ x, σ (σ x) = x^3
  size : 9 < Nat.card K

def standard [Finite K] {m : ℕ} (e : 0 < m) (q : Nat.card K = 3^(2*m+1)) : Twist K where
  σ := RootAction.half 3 m
  twice := RootAction.half_sq 3 m q
  size := by
    rw [q]
    exact lt_of_lt_of_le (by decide : 9 < 3^3)
      (Nat.pow_le_pow_right (by decide) (by omega))

theorem three : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
theorem two : (2 : K) = -1 := eq_neg_of_add_eq_zero_left (by
  rw [show (2 : K)+1 = 3 by norm_num,three])
theorem minus_two : (-2 : K) = 1 := by rw [two,neg_neg]

variable (S : Twist K)

def middle (a : K) := a * S.σ a
def high (a : K) := a^2 * S.σ a

@[simp] theorem middle_zero : middle S 0 = 0 := by simp [middle]
@[simp] theorem high_zero : high S 0 = 0 := by simp [high]
@[simp] theorem middle_one : middle S 1 = 1 := by simp [middle]
@[simp] theorem high_one : high S 1 = 1 := by simp [high]
@[simp] theorem middle_mul (a b : K) : middle S (a*b) = middle S a * middle S b := by
  simp only [middle,map_mul]
  ring
@[simp] theorem high_mul (a b : K) : high S (a*b) = high S a * high S b := by
  simp only [high,map_mul]
  ring
@[simp] theorem middle_neg (a : K) : middle S (-a) = middle S a := by simp [middle]
@[simp] theorem high_neg (a : K) : high S (-a) = -high S a := by simp [high]
@[simp] theorem middle_eq_zero {a : K} : middle S a = 0 ↔ a = 0 := by simp [middle]
@[simp] theorem high_eq_zero {a : K} : high S a = 0 ↔ a = 0 := by simp [high]

theorem high_inverse (a : K) : high S a ^ 2 = a * S.σ (high S a) := by
  rw [high,map_mul,map_pow,S.twice]
  ring

theorem high_injective : Function.Injective (high S) := by
  intro a b e
  by_cases z : b = 0
  · subst b
    rwa [high_zero,high_eq_zero] at e
  have k := high_inverse S a
  rw [e,high_inverse] at k
  exact mul_right_cancel₀ (by simpa using z : S.σ (high S b) ≠ 0) k.symm

theorem high_surjective [Finite K] : Function.Surjective (high S) :=
  Finite.surjective_of_injective (high_injective S)

theorem fixed {a : K} (h : S.σ a = a) : a = 0 ∨ a = 1 ∨ a = -1 := by
  have d := S.twice a
  rw [h,h] at d
  by_cases n : a = 0
  · exact Or.inl n
  have k : a^2 = (1 : K)^2 := mul_right_cancel₀ n (by rw [←pow_succ,one_pow,one_mul]; exact d.symm)
  exact Or.inr (sq_eq_sq_iff_eq_or_eq_neg.mp k)

theorem relation {x y : K} (m : y ≠ 0) (d : x * S.σ y = y * S.σ x) :
    x = 0 ∨ x = y ∨ x = -y := by
  have b : S.σ (x/y) = x/y := by
    rw [map_div₀,div_eq_div_iff (by simpa using m) m,mul_comm,←d]
  rcases fixed S b with b|b|b
  · exact Or.inl ((div_eq_zero_iff.mp b).resolve_right m)
  · exact Or.inr (Or.inl ((div_eq_iff m).mp b |>.trans (one_mul _)))
  exact Or.inr (Or.inr ((div_eq_iff m).mp b |>.trans (neg_one_mul _)))

end QIso.Supplement.Ree
