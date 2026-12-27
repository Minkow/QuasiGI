import Supplement.Suzuki.Group
import Supplement.Ovoid.Restriction

/-!
# The Suzuki pairing on the finite chart

The alternating pairing of homogeneous lifts is the sum of both
norms and the determinant. Reversal contributes one reciprocal
norm at each end.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Suzuki
open Equiv Perm Subgroup
universe v
variable {K : Type v} [Field K] [CharP K 2]
variable (S : Twist K)

def bracket (p q : K × K) : K := p.1*q.2+p.2*q.1

def gap (p q : K × K) := norm S p + norm S q + bracket p q

theorem shift_norm (p q : K × K) :
    norm S (shift S p q) = norm S p + norm S q + (p.2+wt S p.1)*q.1 + p.1*q.2 := by
  simp only [norm,shift,map_add,map_mul,S.twice,wt,CharTwo.add_sq]
  ring_nf
  simp [CharTwo.two_eq_zero]

theorem translate_gap (p x y : K × K) :
    gap S (shift S p x) (shift S p y) = gap S x y := by
  simp only [gap,shift_norm]
  simp only [bracket,shift,wt]
  ring_nf
  simp [CharTwo.two_eq_zero]

theorem scale_gap (a : K) (p q : K × K) :
    gap S (stretch S a p) (stretch S a q) = (a * wt S a) * gap S p q := by
  simp only [gap,stretch_norm]
  simp only [bracket,stretch]
  ring

theorem reverse_gap {p q : K × K} (n : p ≠ 0) (m : q ≠ 0) :
    gap S (reverse S p) (reverse S q) = ((norm S p)⁻¹ * (norm S q)⁻¹) * gap S p q := by
  have a := mt (norm_eq_zero S).mp n
  have b := mt (norm_eq_zero S).mp m
  simp only [gap,reverse_norm]
  simp only [bracket,reverse]
  field_simp
  ring

def pairing : S.chart.Pairing K where
  norm := norm S
  gap := gap S
  zero := norm_eq_zero S
  left p := by simp [gap,bracket]
  right p := by simp [gap,bracket]
  shifts := translate_gap S
  scales a := ⟨_,mul_ne_zero a.ne_zero (mt (wt_eq_zero S).mp a.ne_zero),scale_gap S a⟩
  reciprocal := reverse_norm S
  inversion := reverse_gap S

structure Scales (f : Perm (K × K)) (c : K) : Prop where
  nonzero : c ≠ 0
  size : ∀ p, norm S (f p) = c * norm S p
  form : ∀ p q, bracket (f p) (f q) = c * bracket p q


theorem scales {f : Perm (K × K)} {d : K} (n : d ≠ 0)
    (t : ∀ p, norm S (f p) = d * norm S p)
    (g : ∀ p q, gap S (f p) (f q) = d * gap S p q) : Scales S f d := by
  refine ⟨n,t,fun p q => ?_⟩
  have r := g p q
  simp only [gap,t,mul_add] at r
  exact add_left_cancel r

end QIso.Supplement.Suzuki
