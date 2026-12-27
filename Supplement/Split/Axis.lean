import Supplement.Gallery.Root
import Supplement.Weyl.Reflection

/-!
# Two rank-one separation arguments

If an upper translation has commutator with a lower translation
centralizing the latter, the upper parameter vanishes. Commuting
with the whole lower group and one nonzero upper translation
already implies commuting with the standard reflection.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe v
variable {K G : Type v} [Field K] [Group G]

namespace Separation
variable (R : Axis K G)

theorem test {t : K} (h : Commute ⁅R.X t,R.Y 1⁆ (R.Y 1)) : t = 0 := by
  have k := (h.mul_left (Commute.refl _)).eq
  rw [commutatorElement_def,inv_mul_cancel_right,←R.neg] at k
  unfold Axis.X Axis.Y at k
  simp only [←map_mul] at k
  have e := congrArg (fun m : SL(2,K) => m.val 0 0) (R.faithful k)
  simp [Axis.upper,Axis.lower] at e
  rw [add_mul,one_mul,neg_add,add_comm (-t),add_assoc,neg_add_cancel,add_zero,neg_eq_zero] at e
  exact (mul_eq_zero.mp e).elim id id

theorem reflect {t : K} {g : G} (n : t ≠ 0) (a : Commute (R.X t) g)
    (c : ∀ b, Commute (R.Y b) g) : Commute R.s g := by
  have m : Commute (R.word t (-t⁻¹)) g := (a.mul_left (c _)).mul_left a
  have h := R.exchange n ((t^2)⁻¹)
  rw [mul_inv_cancel₀ (pow_ne_zero _ n)] at h
  have b := m.inv_left.mul_left ((c (-(t^2)⁻¹)).mul_left m)
  rw [←h,inv_mul_cancel_left] at b
  exact (b.mul_left (c _)).mul_left b

end Separation

end QIso.Supplement.SimplyLaced
