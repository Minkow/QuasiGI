import Supplement.Ree.Group
import Supplement.Ree.Scalar

/-!
# Two coefficients on an axis

A linear combination of the identity and the Tits automorphism
is determined by its values at one and a nonfixed scalar. If its
image lies on one prime-field line then it vanishes. Indeed two
evaluations would otherwise inject the field into nine points.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Ree
open Equiv Perm Subgroup Ovoid
universe v
variable {K : Type v} [Field K] [CharP K 3]
variable (S : Twist K)

def Binomial (f : K → K) := ∃ a b, ∀ x, f x = a * S.σ x + b * x

variable {S} {f g : K → K}

theorem coefficients [Finite K] (S : Twist K) {a b c d : K}
    (h : ∀ t, a*S.σ t + b*t = c*S.σ t + d*t) : a = c ∧ b = d := by
  obtain ⟨x,n⟩ := moves S
  have k := h 1
  rw [map_one,mul_one,mul_one,mul_one,mul_one] at k
  have u : a = c := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr n)
    linear_combination h x - x * k
  rw [u] at k
  exact ⟨u,add_left_cancel k⟩

namespace Binomial

theorem add (h : Binomial S f) (x y : K) : f (x+y) = f x + f y := by
  obtain ⟨a,b,r⟩ := h
  rw [r,r,r,map_add]
  ring

theorem neg (h : Binomial S f) (x : K) : f (-x) = -f x := by
  obtain ⟨a,b,r⟩ := h
  rw [r,r,map_neg]
  ring

theorem scale (h : Binomial S f) (d : K) : Binomial S (fun t => d * f t) := by
  obtain ⟨a,b,r⟩ := h
  exact ⟨d*a,d*b,fun t => by simp only [r]; ring⟩

theorem difference (a : Binomial S f) (b : Binomial S g) :
    Binomial S (fun t => f t - g t) := by
  obtain ⟨c,d,h⟩ := a
  obtain ⟨e,l,k⟩ := b
  exact ⟨c-e,d-l,fun t => by simp only [h,k]; ring⟩

theorem coordinates [Finite K] (h : ∀ x, Binomial S (fun t => f t * S.σ x + g t * x)) :
    Binomial S f ∧ Binomial S g := by
  obtain ⟨x,n⟩ := moves S
  have k := ((h x).difference ((h 1).scale x)).scale ((S.σ x - x)⁻¹)
  have a : Binomial S f := by
    convert k using 1
    funext t
    rw [map_one]
    field_simp [sub_ne_zero.mpr n]
    ring
  refine ⟨a,?_⟩
  convert (h 1).difference a using 1
  funext t
  rw [map_one]
  ring

theorem detect [Finite K] (h : Binomial S f) {x : K} (n : f x ≠ 0) :
    ∃ s : K, Function.Injective (fun t => (f t, f (s*t))) := by
  obtain ⟨s,k⟩ := moves S
  obtain ⟨a,b,j⟩ := h
  refine ⟨s,fun t u e => ?_⟩
  obtain ⟨l,r⟩ := Prod.mk.inj e
  simp only [j,map_mul] at l r
  by_cases z : a = 0
  · have m : b ≠ 0 := fun p => n (by simp [j,z,p])
    simpa [z,m] using l
  apply S.σ.injective
  apply mul_left_cancel₀ (mul_ne_zero z (sub_ne_zero.mpr k))
  linear_combination r - s * l

theorem thin [Finite K] (h : Binomial S f) (a : K)
    (l : ∀ t, f t = 0 ∨ f t = a ∨ f t = -a) (x : K) : f x = 0 := by
  by_contra n
  obtain ⟨s,i⟩ := h.detect n
  let T : Finset K := {0,a,-a}
  have w : T.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])) 1)
  have m (t : K) : f t ∈ T := by simpa [T] using l t
  let k (t : K) : T × T := (⟨_,m t⟩,⟨_,m (s*t)⟩)
  have d : Function.Injective k := fun _ _ e =>
    i (congrArg (fun p : T × T => (p.1.val,p.2.val)) e)
  have b := Nat.card_le_card_of_injective k d
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := T),Fintype.card_coe] at b
  exact S.size.not_ge (b.trans (Nat.mul_le_mul w w))

end Binomial

end QIso.Supplement.Ree
