import Mathlib.Algebra.QuadraticAlgebra
import Supplement.SmallRank.Quadratic

/-!
# The quadratic algebra of an anisotropic plane

The polynomial is X²-cX+d. Its norm is exactly the normalized
binary form, with the same signs in all characteristics.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.NormCircle
open Module Subgroup
universe v
variable {K : Type v} [Field K] {c d : K}

abbrev Extension (c d : K) := QuadraticAlgebra K (-d) c

def components (c d : K) : Extension c d ≃ₗ[K] K × K where
  toFun z := (z.re,z.im)
  invFun z := ⟨z.1,z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def norm (c d : K) : Extension c d →* K where
  toFun z := z.re*z.re+c*z.re*z.im+d*z.im*z.im
  map_one' := by change 1*1+c*1*0+d*0*0 = _; ring
  map_mul' z w := by
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    ring

theorem value (z : Extension c d) :
    norm c d z = z.re*z.re+c*z.re*z.im+d*z.im*z.im := rfl

def bar (c d : K) : Extension c d ≃ₗ[K] Extension c d where
  toFun z := ⟨z.re+c*z.im,-z.im⟩
  invFun z := ⟨z.re+c*z.im,-z.im⟩
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  map_add' z w := by ext <;> simp <;> ring
  map_smul' a z := by ext <;> simp; ring

theorem bar_bar (z : Extension c d) : bar c d (bar c d z) = z := (bar c d).left_inv _

theorem bar_mul (z w : Extension c d) : bar c d (z*w) = bar c d z * bar c d w := by
  ext <;> simp [bar] <;> ring

theorem bar_norm (z : Extension c d) : norm c d (bar c d z) = norm c d z := by
  simp [bar,value]
  ring

theorem product (z : Extension c d) :
    z * bar c d z = algebraMap K (Extension c d) (norm c d z) := by
  ext <;> simp [bar,value,QuadraticAlgebra.algebraMap_eq] <;> ring

def Anisotropic (c d : K) := ∀ z : Extension c d, norm c d z = 0 → z = 0

theorem domain (h : Anisotropic c d) : IsDomain (Extension c d) := by
  letI : NoZeroDivisors (Extension c d) := by
    constructor
    intro x y t
    have u := congrArg (norm c d) t
    rw [map_mul,show norm c d 0 = 0 by simp [value]] at u
    exact (mul_eq_zero.mp u).imp (h x) (h y)
  exact NoZeroDivisors.to_isDomain _

end QIso.Supplement.NormCircle
