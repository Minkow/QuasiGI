import Supplement.RankOneKernel.Image

/-!
# A nontrivial adjacent group detects the open cell

The first factor need not be given as an embedding. Rank-one
elements act on the two subgroups of a length-two string.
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

abbrev C (f g : SL(2,K) →* G) := ⁅X f,X g⁆

structure Neighbor (f g : SL(2,K) →* G) : Prop where
  nonzero : X g ≠ ⊥
  cross : ⁅Y f,X g⁆ = ⊥
  first : ⁅X f,C f g⁆ = ⊥
  second : ⁅X g,C f g⁆ = ⊥
  back : ⁅Y f,C f g⁆ = X g

namespace Neighbor
variable (h : Neighbor f g)
include h

theorem distinct : X g ≠ C f g := by
  intro e
  apply h.nonzero
  calc
    X g = ⁅Y f,C f g⁆ := h.back.symm
    _ = ⁅Y f,X g⁆ := congrArg (fun H : Subgroup G => ⁅Y f,H⁆) e.symm
    _ = ⊥ := h.cross

theorem move_turn (a : Kˣ) :
    move (f (turn (std K) a)) (X g) = C f g := by
  let H := X g ⊔ C f g
  have u : ⁅X f,H⁆ = C f g := block rfl h.first h.second
  have v : ⁅Y f,H⁆ = X g := by
    unfold H
    rw [sup_comm]
    exact block h.back h.cross ((commutator_comm _ _).trans h.second)
  have m : move (f (turn (std K) a)) H = H := by
    have c := normalizes (u.le.trans le_sup_right)
    have d := normalizes (v.le.trans le_sup_left)
    rw [Pin.word,map_mul,map_mul]
    exact move_iff.mpr (mul_mem (mul_mem (c (x_mem f _)) (d (y_mem f _))) (c (x_mem f _)))
  refine (congrArg (move (f (turn (std K) a))) v.symm).trans ?_
  rw [StringLaw.conjugate,m,show move (f (turn (std K) a)) (Y f) = X f from swap f false a,u]

theorem shift : move (s f) (X g) = C f g := by
  simpa only [turn_one] using h.move_turn 1

end Neighbor

end AxisMap

end QIso.Supplement.SimplyLaced
