import Supplement.Ovoid.Group
import Supplement.Suzuki.Weights
import Supplement.RootAction.Frobenius

/-!
# The Suzuki permutation model

Permutations compose from the left. Adding p on the right to
the variable point q puts the twist on the first coordinate of p.
The point stabilizer will be deduced from the norm.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Suzuki
open Equiv Perm Subgroup
universe v
variable {K : Type v} [Field K] [CharP K 2]
variable (S : Twist K)

def standard [Finite K] {m : ℕ} (e : 0 < m) (q : Nat.card K = 2^(2*m+1)) : Twist K where
  σ := RootAction.half 2 m
  twice := RootAction.half_sq 2 m q
  size := by
    rw [q]
    exact lt_of_lt_of_le (by decide : 2 < 2^3)
      (Nat.pow_le_pow_right (by decide) (by omega))

def shift (p q : K × K) : K × K :=
  (p.1+q.1, p.2+q.2+S.σ p.1*q.1)

def opposite (p : K × K) : K × K := (p.1, p.2+wt S p.1)

@[simp] theorem shift_zero (p : K × K) : shift S p 0 = p := by simp [shift]
@[simp] theorem zero_shift (p : K × K) : shift S 0 p = p := by simp [shift]
@[simp] theorem shift_opposite (p : K × K) : shift S p (opposite S p) = 0 := by
  simp [shift,opposite,wt,CharTwo.add_cancel_left,CharTwo.add_self_eq_zero,mul_comm]

@[simp] theorem opposite_shift (p : K × K) : shift S (opposite S p) p = 0 := by
  rw [show shift S (opposite S p) p = shift S p (opposite S p) by
    simp only [shift,opposite]
    rw [add_comm (p.2 + _)]]
  exact shift_opposite S p

theorem shift_assoc (p q r : K × K) : shift S p (shift S q r) = shift S (shift S p q) r := by
  simp only [shift,map_add]
  congr 1 <;> ring

theorem stretch_shift (a : K) (p q : K × K) :
    stretch S a (shift S p q) = shift S (stretch S a p) (stretch S a q) := by
  simp only [stretch,shift,map_mul,wt]
  congr 1 <;> ring

theorem reverse_stretch (a : Kˣ) (p : K × K) :
    reverse S (stretch S a p) = stretch S (↑a⁻¹ : K) (reverse S p) := by
  have n := a.ne_zero
  have m := (map_ne_zero_iff S.σ S.σ.injective).mpr n
  simp only [reverse,stretch_norm]
  simp only [stretch,wt,Units.val_inv_eq_inv_val,map_inv₀]
  congr 1 <;> field_simp

def Twist.chart : Ovoid (K × K) Kˣ where
  shift := shift S
  opposite := opposite S
  stretch a := stretch S a
  reverse := reverse S
  shift_zero := shift_zero S
  zero_shift := zero_shift S
  shift_opposite := shift_opposite S
  opposite_shift := opposite_shift S
  shift_assoc := shift_assoc S
  stretch_one := stretch_one S
  stretch_zero _ := stretch_zero S _
  stretch_mul _ _ := stretch_mul S _ _
  stretch_shift _ := stretch_shift S _
  faithful := by
    intro a b e
    apply Units.ext
    have d : stretch S a (1,0) = stretch S b (1,0) := congrFun e _
    simpa [stretch] using congrArg Prod.fst d
  reverse_ne := reverse_nonzero S
  reverse_twice := reverse_twice S
  reverse_stretch := reverse_stretch S

abbrev group := S.chart.group

@[simp] theorem chart_shift (p q : K × K) : S.chart.shift p q = shift S p q := rfl
@[simp] theorem chart_opp (p : K × K) : S.chart.opposite p = opposite S p := rfl
@[simp] theorem chart_stretch (a : Kˣ) (p : K × K) :
    S.chart.stretch a p = stretch S a p := rfl


theorem U_square (p : K × K) :
    S.chart.U p * S.chart.U p = S.chart.U (0,wt S p.1) := by
  rw [Ovoid.U_mul,chart_shift]
  simp [shift,wt,CharTwo.add_self_eq_zero,mul_comm]

end QIso.Supplement.Suzuki
