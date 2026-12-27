import Supplement.Ree.Group

/-!
# An affine quadratic form on the five coordinates

Under a right translation the five coordinates change affinely.
Taking differences removes the translation part. The remaining
triangular action preserves the quadratic form.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Ree
open Equiv Perm Subgroup Ovoid
universe v
variable {K : Type v} [Field K] [CharP K 3]
variable (S : Twist K)

theorem shift_u (p q : Triple K) :
    u S (shift S p q) = u S q + u S p - p.1*q.2.2 - p.1^2*q.2.1 +
      q.1*(p.1*p.2.1-p.2.2-high S p.1) := by
  simp only [shift,u,middle,high,map_add,map_mul,S.twice,add_pow_char _ _ 3]
  apply sub_eq_zero.mp
  ring_nf
  simp [three]

theorem shift_v (p q : Triple K) :
    v S (shift S p q) = v S q + v S p - S.σ p.1*u S q + p.2.1*q.2.2 +
      q.2.1*(p.2.2+p.1*p.2.1) + q.1*(-p.2.1^2 + middle S p.1*p.2.1 + S.σ p.1*p.2.2) := by
  simp only [v,u,shift,middle,map_add,map_sub,map_mul,S.twice,add_pow_char _ _ 3]
  apply sub_eq_zero.mp
  ring_nf
  simp [three]

def form (p q : Triple K) := p.1 * v S q + v S p * q.1 + p.2.1 * u S q +
  u S p * q.2.1 + 2*p.2.2*q.2.2

def gap (p q : Triple K) := norm S p + norm S q - form S p q

theorem gap_formula (p q : Triple K) : gap S p q =
    (p.1-q.1)*(v S p-v S q) + (p.2.1-q.2.1)*(u S p-u S q) + (p.2.2-q.2.2)^2 := by
  unfold gap norm form
  ring

theorem translate_gap (p x y : Triple K) :
    gap S (shift S p x) (shift S p y) = gap S x y := by
  rw [gap_formula,gap_formula,shift_v,shift_v,shift_u,shift_u]
  simp only [shift,middle,high]
  apply sub_eq_zero.mp
  ring_nf
  simp [three]

end QIso.Supplement.Ree
