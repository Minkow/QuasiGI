import Supplement.Amalgam.Blocks

/-!
# Reading the last component of a rank-one string

The lower parameter fixes the starting element. The upper
parameter fixes the end group. In the turn word the first lower
factor can change the commutator only in the lower subgroup.
Disjointness identifies its last component.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

variable {G : Type v} [Group G]

theorem upper_value {L Z : Subgroup G} {x y g m z : G}
    (e : L ⊓ Z = ⊥) (b : g ∈ L) (t : z ∈ Z) (c : Commute z g)
    (k : ⁅x,g⁆ = m*z) (a : Commute y g) (f : MulAut.conj y m ∈ L)
    (j : ⁅y,z⁆ ∈ L) (r : MulAut.conj (x*y*x) g ∈ Z)
    (u : ∀ w ∈ Z, Commute x w) :
    MulAut.conj (x*y*x) g = z := by
  have s : MulAut.conj (x*y*x) g = MulAut.conj y (MulAut.conj x g) := by
    apply (MulAut.conj x).injective
    have h : MulAut.conj x (MulAut.conj (x*y*x) g) = MulAut.conj (x*y*x) g :=
      (u _ r).mul_inv_cancel
    rw [h,map_mul,map_mul,MulAut.mul_apply,MulAut.mul_apply]
  apply mul_right_cancel (b := z⁻¹)
  rw [mul_inv_cancel]
  have h : MulAut.conj (x*y*x) g * z⁻¹ ∈ L ⊓ Z := by
    refine ⟨?_,Z.mul_mem r (Z.inv_mem t)⟩
    have v : MulAut.conj y g = g := a.mul_inv_cancel
    rw [s,Pin.subtract (x := x) (y := g),k,map_mul,map_mul,v,Pin.subtract (x := y) (y := z),
      ←mul_assoc (MulAut.conj y m),mul_assoc _ z,c.eq,←mul_assoc,mul_inv_cancel_right]
    exact L.mul_mem (L.mul_mem f j) b
  rwa [e,mem_bot] at h

end QIso.Supplement.TwoLengths
