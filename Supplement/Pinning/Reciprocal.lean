import Supplement.Pinning.Turn
import Supplement.Weyl.Ratios

/-!
# Recovering the opposite multiplier and handling orthogonal labels
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe v
variable {K G : Type v} [Field K] [Group G]

namespace Pin
variable (R : Axis K G)

theorem reciprocal {g : G} {c : Kˣ}
    (h : move g R.negRoot = R.negRoot)
    (k : ∀ t, MulAut.conj g (R.X t) = R.X (c*t)) : Weight R g c := by
  refine ⟨k,fun y => ?_⟩
  obtain ⟨s,w⟩ := R.target h (-(1 : K)⁻¹)
  obtain ⟨b,u⟩ := R.target h (-1)
  obtain ⟨v,m⟩ := R.target h (- -y)
  have f := R.reflected (g := fun t => c*t) k one_ne_zero w (a := 1) u
  have n : (↑c : K) * (1 ^ 2 * 1) ≠ 0 := by simp
  have e := R.transfer (R.parameter n f)
    (R.reflected (g := fun t => c*t) k one_ne_zero w (a := -y) m)
  dsimp only at e
  rw [one_pow,one_mul,mul_neg,mul_one,neg_inj,pow_two,mul_assoc] at e
  have a := mul_left_cancel₀ c.ne_zero e
  rw [neg_neg] at m
  rw [m,a,←mul_assoc,Units.inv_mul,one_mul]

theorem orthogonal {g : G} (a : Kˣ) (x : ∀ t, Commute (R.X t) g)
    (y : ∀ t, Commute (R.Y t) g) : Commute (R.scale a) g := by
  have m := ((x a).mul_left (y (-(↑(a⁻¹) : K)))).mul_left (x a)
  have k : Commute R.s g := ((x 1).mul_left (y (-1))).mul_left (x 1)
  rw [←word,turn] at m
  simpa only [mul_inv_cancel_right] using m.mul_left k.inv_left

end Pin

end QIso.Supplement.SimplyLaced
