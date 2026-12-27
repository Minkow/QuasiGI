import Supplement.Ree.Distinguish

/-!
# The first and last coordinates of a chart similarity

The image of the third axis determines the multiplier. Evaluating
the polar form against that axis separates the ordinary and
twisted powers of the test parameter.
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

theorem multiplier : ∃ a : Kˣ, d = high S a^2 ∧ ∀ t, f (Z t) = Z (high S a * t) := by
  let c := (f (Z 1)).2.2
  have h : f (Z 1) = Z c := s.last_axis 1
  have j : c^2 = d := by
    have b := s.size (Z 1)
    rwa [h,z_norm,z_norm,one_pow,mul_one] at b
  have n : c ≠ 0 := fun e => s.nonzero (by rw [←j,e]; simp)
  obtain ⟨b,m⟩ := high_surjective S c
  have u : b ≠ 0 := fun k => n (m.symm.trans (by rw [k,high_zero]))
  refine ⟨Units.mk0 b u,by rw [Units.val_mk0,m,j],fun t => ?_⟩
  let y := (f (Z t)).2.2
  have v : f (Z t) = Z y := s.last_axis t
  have l := s.polar (Z 1) (Z t)
  rw [h,v,zz,zz,←j] at l
  rw [v,Units.val_mk0,m]
  apply congrArg Z
  apply mul_left_cancel₀ (mul_ne_zero (by rw [two]; simp : (2 : K) ≠ 0) n)
  rw [l]
  ring

theorem ends {a : Kˣ} (e : d = high S a^2)
    (h : ∀ t, f (Z t) = Z (high S a * t)) (p : Triple K) :
    (f p).1 = a*p.1 ∧ (f p).2.2 = high S a * p.2.2 := by
  have r (t : K) : ((f p).1*S.σ (high S a)) * S.σ t + ((f p).2.2*high S a)*t =
      (d*p.1)*S.σ t + (d*p.2.2)*t := by
    have m := s.polar p (Z t)
    rw [h,form_z,form_z,map_mul] at m
    linear_combination -m
  obtain ⟨j,k⟩ := coefficients S r
  have n := mt (high_eq_zero S).mp a.ne_zero
  constructor
  · apply mul_right_cancel₀ (by simp : S.σ (high S a) ≠ 0)
    rw [j,e,high_inverse]
    ring
  apply mul_right_cancel₀ n
  rw [k,e]
  ring

end Scales

theorem prescribe (p : Triple K) (x : K) (n : x ≠ 0) :
    ∃ q : Triple K, q.1 = x ∧ q.2.1 = p.2.1 ∧ u S q = u S p := by
  let t := x^2*p.2.1 + S.σ p.2.1 - x^3*S.σ x - u S p
  refine ⟨(x,p.2.1,t/x),rfl,rfl,?_⟩
  change x^2*p.2.1-x*(t/x)+S.σ p.2.1-x^3*S.σ x = _
  rw [mul_div_cancel₀ _ n]
  unfold t
  ring

end QIso.Supplement.Ree
