import Supplement.RankOneKernel.Central
import Supplement.RankOneKernel.Remainder

/-!
# The central involution cannot disappear

The only remaining case is odd characteristic. If the
reflection were its own inverse, its two words would give
inverse commutator components. Squares of all reflected
elements would then lie in the starting root group.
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

theorem excludes (odd : (2:K) ≠ 0) (e : s f * s f = 1) : False := by
  have w : s f = (s f)⁻¹ := eq_inv_of_mul_eq_one_left e
  have d : s f = x f 1 * y f (-1) * x f 1 := by
    unfold s Axis.s Axis.reflection
    rw [map_mul,map_mul]
  rw [d] at w
  have m : C f g ≤ X g := by
    intro u k
    rw [←h.shift] at k
    obtain ⟨v,p,rfl⟩ := k
    obtain ⟨z,q,rfl⟩ := squares odd p
    have l := move_intro (s f) q
    rw [h.shift,d] at l
    change MulAut.conj (s f) (z*z) ∈ _
    rw [map_mul,d]
    exact h.twice (x_mem f 1) (y_mem f (-1)) q l w
  apply h.nonzero
  exact eq_bot_iff.mpr (h.back.ge.trans ((commutator_mono le_rfl m).trans h.cross.le))

theorem faithful : Function.Injective f := by
  intro u v e
  have k : f (u⁻¹*v) = 1 := by rw [map_mul,map_inv,e,inv_mul_cancel]
  apply inv_mul_eq_one.mp
  by_contra n
  exact (h.center_case k n).elim (fun a b => h.excludes a b)

end Neighbor

end AxisMap

end QIso.Supplement.SimplyLaced
