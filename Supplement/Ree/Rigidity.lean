import Supplement.Ree.Recover

/-!
# The remaining coordinate of a similarity

On each fibre of the second and fourth coordinates, the second
and fourth image coordinates are constant. Vary the first
coordinate on this fibre. Two different nonzero squares suffice
to force the middle weight.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Ree
open Equiv Perm Subgroup Ovoid
universe v
variable {K : Type v} [Field K] [CharP K 3]
variable (S : Twist K)

namespace Scales
variable {S} {f : Perm (Triple K)} {d : K} (s : Scales S f d) [Finite K]
include s

theorem comparison {a : Kˣ} (e : d = high S a^2) (h : ∀ t, f (Z t) = Z (high S a * t))
    (p : Triple K) (x : K) (n : x ≠ 0) :
    u S (f p) - a*high S a*u S p =
      ((a : K)*x)^2 * ((f p).2.1-middle S a*p.2.1) +
        S.σ ((f p).2.1-middle S a*p.2.1) := by
  obtain ⟨q,k,b,t⟩ := prescribe S p x n
  obtain ⟨l,m⟩ := s.column b t
  obtain ⟨y,z⟩ := s.ends e h q
  rw [←m,←t,←l,←b,←k,←stretch_u]
  simp only [u,y,z,stretch,map_sub]
  ring

theorem middle_weight {a : Kˣ} (e : d = high S a^2) (h : ∀ t, f (Z t) = Z (high S a * t))
    (p : Triple K) : (f p).2.1 = middle S a * p.2.1 := by
  obtain ⟨x,n,k,l⟩ := outside S 1
  have b := (s.comparison e h p x n).symm.trans (s.comparison e h p 1 one_ne_zero)
  rw [mul_one,mul_pow] at b
  have t : x^2 ≠ (1 : K)^2 := fun r => (sq_eq_sq_iff_eq_or_eq_neg.mp r).elim k l
  rw [one_pow] at t
  have j : (a : K)^2*x^2 ≠ (a : K)^2 :=
    fun r => t (mul_left_cancel₀ (pow_ne_zero _ a.ne_zero) (r.trans (mul_one _).symm))
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((sub_mul _ _ _).trans
    (sub_eq_zero.mpr (add_right_cancel b)))).resolve_left (sub_ne_zero.mpr j))

theorem rigid : ∃ a : Kˣ, ∀ p, f p = stretch S a p := by
  obtain ⟨a,e,h⟩ := s.multiplier
  refine ⟨a,fun p => ?_⟩
  obtain ⟨x,z⟩ := s.ends e h p
  exact Prod.ext x (Prod.ext (s.middle_weight e h p) z)

end Scales

theorem pair [Finite K] : S.chart.Pair := by
  apply (pairing S).force
  intro f c n t g
  exact (scales S n t g).rigid

end QIso.Supplement.Ree
