import Supplement.Ovoid.Restriction
import Supplement.Ree.Differences

/-!
# The invariant on pairs of Ree points

The involution reverses the order of the five trace coordinates
and rescales by the negative reciprocal norm. A similarity fixing
the origin thus scales the norm and its polar form together.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Ree
open Equiv Perm Subgroup Ovoid
universe v
variable {K : Type v} [Field K] [CharP K 3]
variable (S : Twist K)

theorem scale_gap (a : K) (p q : Triple K) :
    gap S (stretch S a p) (stretch S a q) = high S a^2 * gap S p q := by
  simp only [gap,form,stretch_norm,stretch_u,stretch_v]
  simp only [stretch,high,middle]
  ring

theorem reverse_gap {p q : Triple K} (n : p ≠ 0) (m : q ≠ 0) :
    gap S (reverse S p) (reverse S q) = ((norm S p)⁻¹ * (norm S q)⁻¹) * gap S p q := by
  have a := mt (norm_eq_zero S).mp n
  have b := mt (norm_eq_zero S).mp m
  simp only [gap,form,reverse_norm,reverse_u,reverse_v]
  simp only [reverse]
  field_simp
  ring

def pairing : S.chart.Pairing K where
  norm := norm S
  gap := gap S
  zero := norm_eq_zero S
  left p := by simp [gap,form]
  right p := by simp [gap,form]
  shifts := translate_gap S
  scales a := ⟨_,pow_ne_zero 2 (mt (high_eq_zero S).mp a.ne_zero),scale_gap S a⟩
  reciprocal := reverse_norm S
  inversion := reverse_gap S

structure Scales (f : Perm (Triple K)) (d : K) : Prop where
  nonzero : d ≠ 0
  size : ∀ p, norm S (f p) = d * norm S p
  polar : ∀ p q, form S (f p) (f q) = d * form S p q

theorem scales {f : Perm (Triple K)} {d : K} (n : d ≠ 0)
    (t : ∀ p, norm S (f p) = d * norm S p)
    (g : ∀ p q, gap S (f p) (f q) = d * gap S p q) : Scales S f d := by
  refine ⟨n,t,fun p q => ?_⟩
  have r := g p q
  simp only [gap,t,mul_sub,mul_add] at r
  exact sub_right_injective r

end QIso.Supplement.Ree
