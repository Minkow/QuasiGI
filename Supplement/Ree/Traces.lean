import Supplement.Ree.Field

/-!
# Coordinates of the Ree ovoid

We use (1.2)–(1.5) of De Medts and Weiss, The norm of a Ree group.
The two trace coordinates make the norm quadratic in the five
affine coordinates. We keep four auxiliary polynomials to avoid
expanding high powers of the traces.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Ree
universe v
variable {K : Type v} [Field K] [CharP K 3]
variable (S : Twist K)

abbrev Triple (F : Type v) := F × F × F

def u (p : Triple K) :=
  p.1^2 * p.2.1 - p.1*p.2.2 + S.σ p.2.1 - p.1^3 * S.σ p.1

def v (p : Triple K) :=
  S.σ p.1 * S.σ p.2.1 - S.σ p.2.2 + p.1*p.2.1^2 + p.2.1*p.2.2 - p.1^3 * (S.σ p.1)^2

def norm (p : Triple K) := p.1 * v S p + p.2.1 * u S p + p.2.2^2

def delta (p : Triple K) := p.2.1 - p.1*S.σ p.1
def tail (p : Triple K) := p.2.2 - p.1*delta S p
def mate (p : Triple K) := v S p + S.σ p.1 * u S p + p.2.2 * delta S p
def aux (p : Triple K) := p.2.1 * delta S p - S.σ p.1 * p.2.2

@[simp] theorem u_zero : u S 0 = 0 := by simp [u]
@[simp] theorem v_zero : v S 0 = 0 := by simp [v]
@[simp] theorem norm_zero : norm S 0 = 0 := by simp [norm]

theorem twist_b (p : Triple K) : S.σ p.2.1 = u S p + p.1*tail S p := by
  unfold u tail delta
  ring

theorem twist_c (p : Triple K) :
    S.σ p.2.2 = -mate S p - S.σ p.1 * u S p - p.2.1 * tail S p := by
  unfold mate v u tail delta
  apply sub_eq_zero.mp
  ring_nf
  simp [three]

theorem twist_u (p : Triple K) :
    S.σ (u S p) = S.σ p.1 * v S p + p.2.1 * aux S p := by
  simp only [u,map_add,map_sub,map_mul,map_pow,S.twice,v,aux,delta]
  ring

theorem tail_norm (p : Triple K) :
    tail S p ^ 2 + p.1 * mate S p + delta S p * S.σ p.2.1 = norm S p := by
  rw [twist_b]
  unfold mate norm tail delta
  ring

theorem twist_v (p : Triple K) :
    S.σ (v S p) = -tail S p * norm S p - u S p * mate S p := by
  have b : p.1^3 * p.2.1^3 - p.2.2^3 - (S.σ p.1)^3 * (p.1^3)^2 = -(tail S p)^3 := by
    simp only [tail,delta,sub_pow_char (p := 3),mul_pow]
    ring
  calc
    _ = -(tail S p)^3 + S.σ p.1 * S.σ p.2.1 ^ 2 + S.σ p.2.1 * S.σ p.2.2 := by
      simp only [v,map_add,map_sub,map_mul,map_pow,S.twice]
      rw [←b]
      ring
    _ = _ := by
      rw [twist_c,←tail_norm,twist_b]
      unfold delta
      ring

theorem six : (6 : K) = 0 := by
  rw [show (6 : K) = 2 * 3 by norm_num,three,mul_zero]

theorem twist_norm (p : Triple K) :
    S.σ (norm S p) = v S p * mate S p + norm S p * aux S p := by
  simp only [norm,map_add,map_mul,map_pow,twist_v,twist_u]
  rw [twist_b,twist_c]
  unfold mate aux tail delta
  apply sub_eq_zero.mp
  ring_nf
  simp [three,six]

end QIso.Supplement.Ree
