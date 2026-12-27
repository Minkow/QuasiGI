import Supplement.ShortPairs.String

/-!
# Reading the middle parameter by a second interchange

In the reverse direction a central error can be discarded.
The lower element changes the middle factor by an element
of the other two groups. The two sides intersect trivially.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

variable {G : Type v} [Group G]

theorem middle_value {L M : Subgroup G} {x y b m z : G} (e : M ⊓ L = ⊥)
    (i : b ∈ L) (j : m ∈ M) (k : z ∈ L) (a : Commute y b) (c : Commute y z)
    (d : Commute m b) (f : Commute m z) (l : ⁅y,m⁆ ∈ L)
    (r : ⁅x,b⁆ = m*z) (s : MulAut.conj (x*y*x) b ∈ M)
    (t : ∀ u ∈ M, Commute x u) :
    MulAut.conj (x*y*x) b = m := by
  have h : MulAut.conj (x*y*x) b = MulAut.conj y (MulAut.conj x b) := by
    apply (MulAut.conj x).injective
    have w : MulAut.conj x (MulAut.conj (x*y*x) b) = MulAut.conj (x*y*x) b :=
      (t _ s).mul_inv_cancel
    rw [w,map_mul,map_mul,MulAut.mul_apply,MulAut.mul_apply]
  have q : MulAut.conj y b = b := a.mul_inv_cancel
  have p : MulAut.conj y z = z := c.mul_inv_cancel
  apply mul_inv_eq_one.mp
  apply mem_bot.mp
  rw [←e]
  refine ⟨M.mul_mem s (M.inv_mem j),?_⟩
  rw [h,Pin.subtract (x := x) (y := b),r,map_mul,map_mul,q,p,Pin.subtract (x := y) (y := m),
    mul_assoc ⁅y,m⁆ m z,f.eq,mul_assoc _ (z*m) b,mul_assoc z m b,d.eq]
  simp only [←mul_assoc,mul_inv_cancel_right]
  exact L.mul_mem (L.mul_mem l k) i

end QIso.Supplement.TwoLengths
