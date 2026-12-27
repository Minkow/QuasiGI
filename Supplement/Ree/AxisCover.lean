import Supplement.Ree.Axes

/-!
# A line must lie on one of the two axes

Comparing the first trace at opposite parameters forces the
last coordinate to be minus the highest weight of the first
whenever the latter is nonzero. Additivity extends this identity
across the kernel. The first coordinate must then vanish.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Ree
open Equiv Perm Subgroup Ovoid
universe v
variable {K : Type v} [Field K] [CharP K 3]
variable (S : Twist K)

namespace Line
variable {S} {L : K → Triple K} [Finite K] (l : Line S L)
include l

theorem high_on {t : K} (n : (L t).1 ≠ 0) : (L t).2.2 = -high S (L t).1 := by
  have r := l.inner.2.neg t
  have a : (L (-t)).1 = -(L t).1 := l.outer.1.neg t
  have b : (L (-t)).2.1 = -(L t).2.1 := l.inner.1.neg t
  have c : (L (-t)).2.2 = -(L t).2.2 := l.outer.2.neg t
  simp only [u,a,b,c,map_neg] at r
  apply eq_neg_of_add_eq_zero_left
  apply mul_left_cancel₀ n
  rw [mul_zero]
  apply self_neg
  unfold high
  linear_combination -r

theorem axis (x : K) : (L x).1 = 0 := by
  by_contra n
  have e (t : K) : (L t).2.2 = -high S (L t).1 := by
    by_cases z : (L t).1 = 0
    · have a : (L (x+t)).1 = (L x).1 + (L t).1 := l.outer.1.add x t
      rw [z,add_zero] at a
      have b : (L (x+t)).2.2 = (L x).2.2 + (L t).2.2 := l.outer.2.add x t
      have k := l.high_on (show (L (x+t)).1 ≠ 0 by rwa [a])
      rw [a,b,l.high_on n,add_eq_left] at k
      rw [k,z,high_zero,neg_zero]
    exact l.high_on z
  apply n
  apply l.outer.1.thin (L x).1
  intro t
  apply one_line S n
  have r : (L (t+x)).2.2 = (L t).2.2 + (L x).2.2 := l.outer.2.add t x
  have a : (L (t+x)).1 = (L t).1 + (L x).1 := l.outer.1.add t x
  rw [e,e,e,a] at r
  linear_combination -r

theorem point (t : K) : (L t).2.1 = 0 ∨ (L t).2.2 = 0 := by
  have r := l.negative_v t
  have b : (L (-t)).2.1 = -(L t).2.1 := l.inner.1.neg t
  have c : (L (-t)).2.2 = -(L t).2.2 := l.outer.2.neg t
  simp [v,l.axis,b,c] at r
  apply mul_eq_zero.mp
  apply self_neg
  linear_combination r

theorem axes : (∀ t, (L t).2.1 = 0) ∨ ∀ t, (L t).2.2 = 0 := by
  by_cases b : ∀ t, (L t).2.1 = 0
  · exact Or.inl b
  push_neg at b
  obtain ⟨x,n⟩ := b
  refine Or.inr (fun t => ?_)
  rcases l.point t with k|k
  · have a : (L (x+t)).2.1 = (L x).2.1 + (L t).2.1 := l.inner.1.add x t
    rw [k,add_zero] at a
    have e := (l.point (x+t)).resolve_left (by rwa [a])
    have r : (L (x+t)).2.2 = (L x).2.2 + (L t).2.2 := l.outer.2.add x t
    rwa [r,(l.point x).resolve_left n,zero_add] at e
  exact k

end Line

end QIso.Supplement.Ree
