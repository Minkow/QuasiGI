import Supplement.Amalgam.Blocks

/-!
# The two signs on a simple axis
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

def side (b : Bool) : Subgroup G := if b then R.pos else R.negRoot

@[simp] theorem side_pos : side R true = R.pos := rfl
@[simp] theorem side_neg : side R false = R.negRoot := rfl

theorem scale_side (a : Kˣ) (b : Bool) : move (R.scale a) (side R b) = side R b := by
  have h (c : Kˣ) : move (R.scale c) (side R b) ≤ side R b := by
    cases b
    · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
      exact ⟨_,((Weight.diagonal R c).neg t).symm⟩
    rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨_,((Weight.diagonal R c).pos t).symm⟩
  refine le_antisymm (h a) ?_
  have k := move_le (R.scale a) (h a⁻¹)
  rwa [←move_mul,←Weight.scale_mul,mul_inv_cancel,Weight.scale_one,move_one] at k

theorem reflection_side (b : Bool) : move R.s (side R b) = side R (!b) := by
  cases b
  · exact StringLaw.swap_back R
  exact R.swapped

theorem turn_side (a : Kˣ) (b : Bool) : move (turn R a) (side R b) = side R (!b) := by
  rw [turn,move_mul,reflection_side,scale_side]

theorem turn_normalizes {H : Subgroup G} (a : Kˣ) (b : Bool)
    (p : side R b ≤ H.normalizer) (n : side R (!b) ≤ H.normalizer) :
    move (turn R a) H = H := by
  have u : R.pos ≤ H.normalizer := by cases b <;> assumption
  have v : R.negRoot ≤ H.normalizer := by cases b <;> assumption
  rw [word]
  exact move_iff.mpr (mul_mem (mul_mem (u (R.X_mem _)) (v (R.Y_mem _))) (u (R.X_mem _)))

end Pin

end QIso.Supplement.SimplyLaced
