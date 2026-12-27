import Supplement.Ree.Norm

/-!
# Homogeneous reversal identities

Both identities use the same quadratic expression in the norm.
Eliminating it in the second one avoids taking a high power of
the first trace.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Ree
universe v
variable {K : Type v} [Field K] [CharP K 3]
variable (S : Twist K)

def part (p : Triple K) :=
  v S p^2*u S p + v S p*p.2.2*norm S p - p.2.1*norm S p^2

theorem first (p : Triple K) :
    v S p^3 * S.σ (v S p) + norm S p^3 * S.σ (u S p) +
      S.σ (norm S p) * part S p = 0 := by
  rw [twist_u,twist_v,twist_norm]
  unfold part tail mate aux delta norm
  ring

theorem second (p : Triple K) :
    S.σ p.2.2 * norm S p^3 - S.σ (v S p) * part S p +
      S.σ (norm S p) * (-v S p * u S p^2 + u S p*p.2.2*norm S p + p.1*norm S p^2) = 0 := by
  rw [twist_c,twist_v,twist_norm]
  unfold part tail mate aux delta norm
  have nine : (9 : K) = 0 := by rw [show (9 : K) = 3 * 3 by norm_num,three,mul_zero]
  have fifteen : (15 : K) = 0 := by rw [show (15 : K) = 5 * 3 by norm_num,three,mul_zero]
  have eighteen : (18 : K) = 0 := by rw [show (18 : K) = 6 * 3 by norm_num,three,mul_zero]
  ring_nf
  simp [three,six,nine,fifteen,eighteen]

theorem third (p : Triple K) :
    (S.σ (v S p) * S.σ (u S p) + S.σ p.2.2 * S.σ (norm S p)) * norm S p^3 +
      (S.σ (norm S p))^2 * (-v S p * u S p^2 + u S p*p.2.2*norm S p + p.1*norm S p^2) +
        v S p^3 * (S.σ (v S p))^2 = 0 := by
  linear_combination S.σ (v S p) * first S p + S.σ (norm S p) * second S p

def reverse (p : Triple K) : Triple K :=
  (-v S p/norm S p, -u S p/norm S p, -p.2.2/norm S p)

theorem reverse_u (p : Triple K) : u S (reverse S p) = -p.2.1 / norm S p := by
  by_cases z : p = 0
  · simp [z,reverse,u,v]
  have d := mt (norm_eq_zero S).mp z
  have k := (map_ne_zero_iff S.σ S.σ.injective).mpr d
  change (-v S p/norm S p)^2 * (-u S p/norm S p) - (-v S p/norm S p)*(-p.2.2/norm S p)
    + S.σ (-u S p/norm S p) - (-v S p/norm S p)^3 * S.σ (-v S p/norm S p) = _
  simp only [map_div₀,map_neg]
  field_simp
  have t := first S p
  unfold part at t
  linear_combination -t

theorem reverse_v (p : Triple K) : v S (reverse S p) = -p.1 / norm S p := by
  by_cases z : p = 0
  · simp [z,reverse,u,v]
  have d := mt (norm_eq_zero S).mp z
  have k := (map_ne_zero_iff S.σ S.σ.injective).mpr d
  change S.σ (-v S p/norm S p) * S.σ (-u S p/norm S p) - S.σ (-p.2.2/norm S p)
    + (-v S p/norm S p)*(-u S p/norm S p)^2 + (-u S p/norm S p)*(-p.2.2/norm S p) -
      (-v S p/norm S p)^3 * (S.σ (-v S p/norm S p))^2 = _
  simp only [map_div₀,map_neg]
  field_simp
  linear_combination third S p

theorem reverse_norm (p : Triple K) : norm S (reverse S p) = (norm S p)⁻¹ := by
  by_cases n : p = 0
  · simp [n,reverse]
  have d := mt (norm_eq_zero S).mp n
  change (reverse S p).1 * v S (reverse S p) + (reverse S p).2.1 * u S (reverse S p)
    + (reverse S p).2.2^2 = _
  rw [reverse_v,reverse_u]
  simp only [reverse]
  field_simp
  unfold norm
  ring

theorem reverse_ne {p : Triple K} (n : p ≠ 0) : reverse S p ≠ 0 := by
  intro h
  exact (inv_ne_zero (mt (norm_eq_zero S).mp n))
    ((reverse_norm S p).symm.trans (by rw [h,norm_zero]))

theorem reverse_twice (p : Triple K) : reverse S (reverse S p) = p := by
  by_cases n : p = 0
  · simp [n,reverse]
  have a := mt (norm_eq_zero S).mp n
  change (-v S (reverse S p)/norm S (reverse S p),
      -u S (reverse S p)/norm S (reverse S p),-((reverse S p).2.2)/norm S (reverse S p)) = _
  rw [reverse_v,reverse_u,reverse_norm]
  simp [reverse,div_inv_eq_mul,a,neg_div]

end QIso.Supplement.Ree
