import Supplement.ShortPairs.String

/-!
# Polarizing the last coordinate

Comparing the two components of the same commutator
shows that the middle coordinate is additive and its bracket
with the upper group is the polarization of the last one.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

variable {K G : Type v} [Field K] [Group G]
namespace DoubleString
variable {R : Axis K G} {B M Z : Subgroup G} (q : DoubleString R B M Z)
include q

def value (R : Axis K G) (b : G) (f : K → G) (t : K) :=
  ⁅R.X t,b⁆ * (f t)⁻¹

theorem components {x y z w : G} (i : x ∈ M) (j : y ∈ M) (k : z ∈ Z) (l : w ∈ Z)
    (h : x*z = y*w) : x = y ∧ z = w := by
  have e : y⁻¹*x = w*z⁻¹ := inv_mul_eq_iff_eq_mul.mpr
    (by rw [←mul_assoc,←h,mul_inv_cancel_right])
  have t : y⁻¹*x ∈ (B ⊔ M) ⊓ Z :=
    ⟨mem_sup_right (M.mul_mem (M.inv_mem j) i),e.symm ▸ Z.mul_mem l (Z.inv_mem k)⟩
  rw [q.disjoint,mem_bot,inv_mul_eq_one] at t
  exact ⟨t.symm,mul_left_cancel (t ▸ h)⟩

variable {b : G} {f : K → G} (n : ∀ a, f a ∈ Z)
  (m : ∀ a, value R b f a ∈ M)
include n m

theorem expand (x y : K) :
    value R b f (x+y) * f (x+y) =
      value R b f y * value R b f x * (⁅R.X x,value R b f y⁆ * f y * f x) := by
  let c := ⁅R.X x,value R b f y⁆
  have l : c ∈ Z := q.next (commutator_mem_commutator (R.X_mem x) (m y))
  have a : MulAut.conj (R.X x) (f y) = f y :=
    (StringLaw.quiet q.last (n y) (R.X_mem x)).symm.mul_inv_cancel
  have d (t : K) : value R b f t * f t = ⁅R.X t,b⁆ := inv_mul_cancel_right _ _
  have w : ⁅R.X (x+y),b⁆ = MulAut.conj (R.X x) ⁅R.X y,b⁆ * ⁅R.X x,b⁆ := by
    rw [R.plus]
    simp only [commutatorElement_def,MulAut.conj_apply]
    group
  rw [d,w,←d x,←d y,map_mul,a,Pin.subtract (x := R.X x) (y := value R b f y),
    (StringLaw.quiet q.middle l (m y)).eq,mul_assoc (value R b f y) c (f y),mul_assoc (value R b f y),
    ←mul_assoc (c * f y),(StringLaw.quiet q.middle (Z.mul_mem l (n y)) (m x)).eq]
  simp only [mul_assoc,c]

theorem separate (x y : K) :
    value R b f (x+y) = value R b f y * value R b f x ∧
    f (x+y) = ⁅R.X x,value R b f y⁆ * f y * f x := by
  apply q.components (m _) (M.mul_mem (m y) (m x)) (n _) _ (q.expand n m x y)
  exact Z.mul_mem (Z.mul_mem (q.next (commutator_mem_commutator (R.X_mem _) (m _))) (n y)) (n x)

end DoubleString

end QIso.Supplement.TwoLengths
