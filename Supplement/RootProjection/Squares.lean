import Supplement.RootProjection.Remainder
import Supplement.OctagonWeights.Positions

/-!
# Squares across a single intervening line

The intervening line has exponent two. Since each neighboring
root group centralizes it, squares in either wing commute with
the entire other wing.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Suzuki
universe u v w

variable {G : Type v} [Group G] {x y z : G} {N : Subgroup G}

theorem square_image (e : y*y = 1) (h : Commute y ⁅x,y⁆) :
    ⁅x,y⁆ * ⁅x,y⁆ = 1 := by
  have a := cocycle x y y
  rw [e,commutatorElement_one_right,MulAut.conj_apply,h.mul_inv_cancel] at a
  exact a.symm

theorem square_trivial (h : Commute x ⁅x,y⁆) (k : ⁅x,y⁆ * ⁅x,y⁆ = 1) :
    Commute (x*x) y := by
  apply Commute.symm
  apply commutatorElement_eq_one_iff_commute.mp
  rw [cocycle,←commutatorElement_inv,MulAut.conj_apply,h.inv_right.mul_inv_cancel,
    ←mul_inv_rev,k,inv_one]

variable {F : Type v} [Field F] [CharP F 2] {S : Twist F} {P : Link S G}

namespace Link.Intervals
variable (D : P.Intervals)
include D

theorem near {j : ℕ} (h : j+2 < 8) {L : Line F G} (m : L.pos = P.R (j+1))
    (a : x ∈ P.R j) (b : y ∈ P.R (j+2)) : Commute (x*x) y ∧ Commute x (y*y) := by
  have c := commutator_le.mp (D.inside true (by omega : j < j+2) h) _ a _ b
  rw [P.singleton,←show L.pos = P.root true (j+1) from m] at c
  obtain ⟨t,q⟩ := L.member c
  have k : ⁅x,y⁆ * ⁅x,y⁆ = 1 := by rw [←q,L.twice]
  rw [m] at c
  refine ⟨square_trivial (D.adjacent (by omega : j+1 < 8) a c) k,?_⟩
  apply Commute.symm
  apply square_trivial
  · rw [←commutatorElement_inv]
    exact (D.adjacent h c b).symm.inv_right
  rw [←commutatorElement_inv,←mul_inv_rev,k,inv_one]

end Link.Intervals

end QIso.Supplement.Octagon
