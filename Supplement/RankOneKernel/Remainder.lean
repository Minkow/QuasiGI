import Supplement.RankOneKernel.Neighbor

/-!
# The reflected component modulo the second root group

For an upper, lower, upper word carrying the second root
group into the commutator group, the reflected element is
a product of a second-root element and a single commutator.
No quotient of the ambient group is taken.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe v
variable {K G : Type v} [Field K] [Group G]

namespace AxisMap
open Pin StringLaw
variable {f g : SL(2,K) →* G}

namespace Neighbor
variable (h : Neighbor f g)
include h

theorem component {a t b : G} (u : a ∈ X f) (v : t ∈ Y f) (w : b ∈ X g)
    (m : MulAut.conj (a*t*a) b ∈ C f g) :
    ∃ z ∈ X g, MulAut.conj (a*t*a) b = z * ⁅a,b⁆ := by
  have p : ⁅a,b⁆ ∈ C f g := commutator_mem_commutator u w
  have q := h.back.le (commutator_mem_commutator v p)
  refine ⟨_,mul_mem q w,?_⟩
  have d := quiet h.first u m
  have r : MulAut.conj (a*t*a) b = MulAut.conj t (MulAut.conj a b) := by
    apply (MulAut.conj a).injective
    rw [show MulAut.conj a (MulAut.conj (a*t*a) b) = MulAut.conj (a*t*a) b from d.mul_inv_cancel,
      map_mul,MulAut.mul_apply,map_mul,MulAut.mul_apply]
  rw [r,Pin.subtract (x := a),map_mul,Pin.subtract (x := t) (y := ⁅a,b⁆),
    show MulAut.conj t b = b from (quiet h.cross v w).mul_inv_cancel,mul_assoc,
    (quiet h.second w p).symm.eq,←mul_assoc]

theorem minus {a b : G} (u : a ∈ X f) (w : b ∈ X g) : ⁅a⁻¹,b⁆ = ⁅a,b⁆⁻¹ := by
  have p := quiet h.first u (commutator_mem_commutator u w)
  apply mul_right_cancel (b := b)
  rw [←Pin.subtract]
  apply (MulAut.conj a).injective
  rw [←MulAut.mul_apply,←map_mul,mul_inv_cancel,map_one,MulAut.one_apply,map_mul,map_inv,
    show MulAut.conj a ⁅a,b⁆ = ⁅a,b⁆ from p.mul_inv_cancel,Pin.subtract,inv_mul_cancel_left]

theorem twice {a t b : G} (u : a ∈ X f) (v : t ∈ Y f) (w : b ∈ X g)
    (m : MulAut.conj (a*t*a) b ∈ C f g) (e : a*t*a = (a*t*a)⁻¹) :
    MulAut.conj (a*t*a) b * MulAut.conj (a*t*a) b ∈ X g := by
  have r : a⁻¹*t⁻¹*a⁻¹ = a*t*a := by
    rw [mul_assoc,←mul_inv_rev,←mul_inv_rev]
    exact e.symm
  obtain ⟨x,p,l⟩ := h.component u v w m
  obtain ⟨y,q,k⟩ := h.component ((X f).inv_mem u) ((Y f).inv_mem v) w (by rwa [r])
  rw [r,h.minus u w] at k
  have s := quiet h.second q (commutator_mem_commutator u w)
  rw [congrArg₂ (· * ·) l k,mul_assoc,←mul_assoc ⁅a,b⁆,s.symm.eq,mul_inv_cancel_right]
  exact mul_mem p q

end Neighbor

end AxisMap

end QIso.Supplement.SimplyLaced
