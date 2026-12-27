import Supplement.RootCone.Grade
import Supplement.RootCone.Separation

/-!
# Only the top grade survives a bracket of two grade-one roots

Measure height against grade. The strict height increase
forces grade at least two. Separation by a functional in the
three orthogonal coordinates then forces the two inputs to
have opposite coordinates.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

namespace V

def measure (a r s t : ℤ) : V := ⟨a-r-s-t,2*t,s-t,r-s⟩

theorem read (a r s t : ℤ) (x : V) : (measure a r s t).eval x =
    a*x.a + r*x.u + s*x.v + t*x.w := by
  simp only [measure,eval,u,v,w]
  ring

theorem read_top (a r s t : ℤ) : (measure a r s t).eval highest = a*2 := by
  rw [read]
  simp [highest,u,v,w]

theorem level (n : ℤ) (x : V) :
    (V.mk (n-1) (-1) (-1) (-1)).eval x = n*x.a - x.ht := by
  simp only [eval,ht]
  ring

structure Layer (x : V) : Prop where
  pos : x.pos
  first : x.a = 1

variable {x y z : V}

theorem Layer.support (a : x.Layer) (b : y.Layer) (m : z.pos) (p : x.ht < z.ht)
    (q : y.ht < z.ht) (r : Between x y z) : z = highest := by
  let n := max x.ht y.ht
  have l : 0 ≤ n := (height_positive a.pos).le.trans (le_max_left _ _)
  have e : n < z.ht := max_lt p q
  have h := r (V.mk (n-1) (-1) (-1) (-1))
    (by rw [level,a.first,mul_one]; exact sub_nonneg.mpr (le_max_left _ _))
    (by rw [level,b.first,mul_one]; exact sub_nonneg.mpr (le_max_right _ _))
  rw [level] at h
  apply high_unique m.1
  by_contra w
  have t := mul_le_mul_of_nonneg_left (le_of_not_gt w) l
  linarith only [h,e,t]

theorem Layer.bounds (a : x.Layer) :
    1 ≤ x.u^2+x.v^2+x.w^2 ∧ x.u^2+x.v^2+x.w^2 ≤ 3 := by
  have h := x.orthogonal
  rw [a.first] at h
  rcases a.pos.1 with k|⟨k,_⟩
  · unfold short at k
    omega
  omega

theorem Layer.dot (a : x.Layer) (b : y.Layer) :
    -3 ≤ y.u*x.u + y.v*x.v + y.w*x.w := by
  nlinarith only [a.bounds.2,b.bounds.2,sq_nonneg (y.u+x.u),sq_nonneg (y.v+x.v),
    sq_nonneg (y.w+x.w)]

theorem Layer.strict (a : x.Layer) (b : y.Layer) (m : Between x y highest)
    (r s t : ℤ) (p : 0 < r*x.u+s*x.v+t*x.w) : r*y.u+s*y.v+t*y.w < 0 := by
  by_contra n
  have q := le_of_not_gt n
  have h := m (measure (-1) (4*r+y.u) (4*s+y.v) (4*t+y.w))
    (by rw [read,a.first]; linarith only [a.dot b,show 1 ≤ r*x.u+s*x.v+t*x.w by omega])
    (by rw [read,b.first]; nlinarith only [b.bounds.1,q])
  rw [read_top] at h
  norm_num at h

end V

end QIso.Supplement.TwoLengths
