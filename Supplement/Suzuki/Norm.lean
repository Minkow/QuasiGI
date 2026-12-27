import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.FieldTheory.Finite.Basic

/-!
# The Suzuki norm and its reciprocal

Two identities involving the Tits automorphism prove anisotropy
and give the interchange of the two projective coordinates. We
use the coordinates of the Suzuki–Tits Moufang set with right
translations, throughout over the full finite field.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Suzuki
universe v
variable {K : Type v} [Field K] [CharP K 2]

structure Twist (K : Type v) [Field K] [CharP K 2] where
  σ : K ≃+* K
  twice : ∀ x, σ (σ x) = x^2
  size : 2 < Nat.card K

variable (S : Twist K)

def norm (p : K × K) : K := p.1^2 * S.σ p.1 + p.1*p.2 + S.σ p.2

@[simp] theorem norm_zero : norm S 0 = 0 := by simp [norm]

theorem twist_norm (x y : K) :
    S.σ (norm S (x,y)) = y * (x*S.σ x + y) + S.σ x * norm S (x,y) := by
  simp only [norm,map_add,map_mul,map_pow,S.twice]
  ring_nf
  simp [CharTwo.two_eq_zero]

theorem norm_identity (x y : K) :
    x * S.σ (norm S (x,y)) + y*S.σ y = (x*S.σ x + y) * norm S (x,y) := by
  rw [twist_norm]
  unfold norm
  dsimp
  ring

@[simp] theorem norm_eq_zero {p : K × K} : norm S p = 0 ↔ p = 0 := by
  refine ⟨fun h => ?_,fun h => by rw [h,norm_zero]⟩
  obtain ⟨x,y⟩ := p
  have a := norm_identity S x y
  rw [h,map_zero,mul_zero,mul_zero,zero_add] at a
  have b : y = 0 := (mul_eq_zero.mp a).elim id (map_eq_zero_iff S.σ S.σ.injective |>.mp)
  subst y
  simp [norm] at h
  simp [h]

def reverse (p : K × K) := (p.2/norm S p, p.1/norm S p)

theorem reverse_norm (p : K × K) : norm S (reverse S p) = (norm S p)⁻¹ := by
  by_cases n : p = 0
  · simp [n,reverse]
  obtain ⟨x,y⟩ := p
  have a := mt (norm_eq_zero S).mp n
  have b := (map_ne_zero_iff S.σ S.σ.injective).mpr a
  change (y/norm S (x,y))^2 * S.σ (y/norm S (x,y)) +
      (y/norm S (x,y)) * (x/norm S (x,y)) + S.σ (x/norm S (x,y)) = _
  rw [map_div₀,map_div₀]
  field_simp
  calc
    _ = y * (x * S.σ (norm S (x,y)) + y*S.σ y) + S.σ x * norm S (x,y)^2 := by ring
    _ = _ := by
      rw [norm_identity,twist_norm]
      ring

theorem reverse_nonzero {p : K × K} (n : p ≠ 0) : reverse S p ≠ 0 := by
  intro h
  exact (inv_ne_zero (mt (norm_eq_zero S).mp n))
    ((reverse_norm S p).symm.trans (by rw [h,norm_zero]))

theorem reverse_twice (p : K × K) : reverse S (reverse S p) = p := by
  by_cases n : p = 0
  · simp [n,reverse]
  have a := mt (norm_eq_zero S).mp n
  change ((reverse S p).2 / _, (reverse S p).1 / _) = _
  rw [reverse_norm]
  apply Prod.ext <;> simp [reverse,div_inv_eq_mul,a]

end QIso.Supplement.Suzuki
