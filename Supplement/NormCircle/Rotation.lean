import Supplement.NormCircle.Algebra

/-!
# A rotation obtained as a commutator

Conjugation in the quadratic algebra inverts a norm-one
multiplier. Their commutator multiplies by its square. Its
action on 1 gives a second line even in characteristic two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.NormCircle
open Module Subgroup
universe v
variable {K : Type v} [Field K] {c d : K}

open Submodule
local notation "L" => Extension c d

def spin {x : L} (n : norm c d x = 1) : L ≃ₗ[K] L where
  toFun z := x*z
  invFun z := bar c d x*z
  left_inv z := by dsimp; rw [←mul_assoc,mul_comm _ x,product,n,map_one,one_mul]
  right_inv z := by dsimp; rw [←mul_assoc,product,n,map_one,one_mul]
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_smul_comm _ _ _

variable {x : Extension c d} (n : norm c d x = 1)

theorem spin_preserves (z : L) : norm c d (spin n z) = norm c d z := by
  change norm c d (x*z) = _
  rw [map_mul,n,one_mul]

theorem commutes (z : L) : (⁅spin n,bar c d⁆) z = x^2*z := by
  rw [commutatorElement_def]
  change x * (bar c d (bar c d x * bar c d z)) = _
  rw [bar_mul,bar_bar,bar_bar,←mul_assoc,sq]

theorem powers (m : ℕ) (z : L) : (⁅spin n,bar c d⁆^m) z = x^(2*m)*z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',LinearEquiv.mul_apply,commutes,ih,←mul_assoc,←pow_add,Nat.mul_succ,
      Nat.add_comm 2]

theorem period (t : x^(Nat.card K + 1) = 1)
    (m : ℕ) (h : Nat.card K + 1 ∣ 2*m) : ⁅spin n,bar c d⁆^m = 1 := by
  apply LinearEquiv.ext
  intro z
  rw [powers]
  obtain ⟨i,u⟩ := h
  rw [u,pow_mul,t,one_pow,one_mul]
  rfl

theorem moves (t : x^4 ≠ 1) :
    (⁅spin n,bar c d⁆) (1 : L) ∉ (K ∙ (1 : L) : Submodule K L) := by
  rw [commutes,mul_one]
  intro b
  obtain ⟨a,h⟩ := Submodule.mem_span_singleton.mp b
  have l : bar c d (x^2) = x^2 := by
    rw [←h,map_smul]
    have m : bar c d (1 : L) = 1 := by ext <;> simp [bar,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
    rw [m]
  apply t
  have p := product (x^2)
  rw [l,map_pow,n,one_pow,map_one] at p
  rw [show 4 = 2+2 from rfl,pow_add,p]

end QIso.Supplement.NormCircle
