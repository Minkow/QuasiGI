import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.Ring

/-!
# Opposite root groups in an embedded special linear group

The two unipotent subgroups use the upper and lower entries.
The last calculation identifies the unique lower entry that
interchanges them between two upper translations by one.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]

structure Axis (K G : Type v) [Field K] [Group G] where
  j : SL(2,K) →* G
  faithful : Function.Injective j

namespace Axis
variable (R : Axis K G)

def upper (x : K) : SL(2,K) := ⟨!![1,x;0,1], by simp [Matrix.det_fin_two_of]⟩
def lower (x : K) : SL(2,K) := ⟨!![1,0;x,1], by simp [Matrix.det_fin_two_of]⟩

def X (x : K) := R.j (upper x)
def Y (x : K) := R.j (lower x)

theorem inj : Function.Injective R.X := by
  intro x y e
  exact congrArg (fun g : SL(2,K) => g.val 0 1) (R.faithful e)

theorem opposite_inj : Function.Injective R.Y := by
  intro x y e
  exact congrArg (fun g : SL(2,K) => g.val 1 0) (R.faithful e)

theorem plus (x y : K) : R.X (x+y) = R.X x * R.X y := by
  unfold X
  rw [←map_mul]
  apply congrArg R.j
  apply Subtype.ext
  simp [upper,add_comm]

theorem opposite_plus (x y : K) : R.Y (x+y) = R.Y x * R.Y y := by
  unfold Y
  rw [←map_mul]
  apply congrArg R.j
  apply Subtype.ext
  simp [lower]

@[simp] theorem zero : R.X 0 = 1 :=
  mul_left_cancel ((R.plus 0 0).symm.trans (by rw [add_zero,mul_one]))

@[simp] theorem opposite_zero : R.Y 0 = 1 :=
  mul_left_cancel ((R.opposite_plus 0 0).symm.trans (by rw [add_zero,mul_one]))

@[simp] theorem neg (x : K) : R.X (-x) = (R.X x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [←R.plus,neg_add_cancel,R.zero])

@[simp] theorem opposite_neg (x : K) : R.Y (-x) = (R.Y x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [←R.opposite_plus,neg_add_cancel,R.opposite_zero])

theorem sub (x y : K) : R.X (x-y) = R.X x * (R.X y)⁻¹ :=
  by rw [sub_eq_add_neg,R.plus,R.neg]

theorem pow (n : ℕ) : R.X 1 ^ n = R.X n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,R.plus]

def reflection (x : K) := R.X 1 * R.Y x * R.X 1

theorem reflect (a : K) : R.reflection (-1) * R.X a = R.Y (-a) * R.reflection (-1) := by
  unfold reflection X Y
  simp only [←map_mul]
  apply congrArg R.j
  apply Subtype.ext
  simp [upper,lower]

theorem pin {x y : K} (e : R.reflection x * R.X 1 = R.Y y * R.reflection x) : x = -1 := by
  unfold reflection X Y at e
  simp only [←map_mul] at e
  have h := congrArg (fun g : SL(2,K) => g.val 0 1) (R.faithful e)
  simp [upper,lower] at h
  exact eq_neg_of_add_eq_zero_left (by linear_combination h)

end Axis

end QIso.Supplement.Hexagon
