import Supplement.TwoLengths.Binary
import Supplement.TwoLengths.ShortEdge

/-!
# The ordinary-edge test from the simple commutator bound

If the two short groups commuted, both would be the same
reflection image. The antichain property rules this out.
Reversal transports the resulting identity to negative groups.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node
variable {F K G : Type v} [Field F] [Field K] [Group G]
namespace Data
variable {P : Frame F K G} (T : Data P)
open Pin

def shared (b : Bool) := if b then T.U Positive.sum.val else T.U (-Positive.sum.val)

theorem left (b : Bool) : move (P.axis C).s (side (P.axis D) b) = T.shared b := by
  cases b
  · change move _ (P.neg D) = _
    rw [←T.neg,T.action _ _ (V.simple D).1.neg,V.reflect_neg]
    rfl
  change move _ (P.pos D) = _
  rw [←T.pos,T.action _ _ (V.simple D).1]
  rfl

theorem right (b : Bool) : move (P.axis D).s (side (P.axis C) b) = T.shared b := by
  cases b
  · change move _ (P.neg C) = _
    rw [←T.neg,T.action _ _ (V.simple C).1.neg,V.reflect_neg]
    rfl
  change move _ (P.pos C) = _
  rw [←T.pos,T.action _ _ (V.simple C).1]
  rfl

include T

theorem interact : ⁅P.pos C,P.pos D⁆ ≠ ⊥ := by
  intro k
  have a := fixed_of_commutation (K := K) (P.axis C) (P.axis D) k
    (cross P (i := C) (j := D) (by intro h; cases h) true)
  have b := fixed_of_commutation (K := K) (P.axis D) (P.axis C)
    ((commutator_comm _ _).trans k)
    (cross P (i := D) (j := C) (by intro h; cases h) true)
  have e : P.pos C = P.pos D :=
    b.symm.trans ((T.right true).trans ((T.left true).symm.trans a))
  cases P.pos_injective e

variable [Subsingleton Kˣ]

theorem edge (h : ⁅P.pos C,P.pos D⁆ ≤ T.U Positive.sum.val) :
    MixedPair.Edge (K := K) (P.axis C) (P.axis D) := by
  have z : ⁅P.pos C,P.pos D⁆ = T.U Positive.sum.val :=
    (fills (K := K) (P.axis D) T.interact (h.trans_eq (T.left true).symm)).trans (T.left true)
  have all (b : Bool) : ⁅side (P.axis C) b,side (P.axis D) b⁆ = T.shared b := by
    cases b
    · have e := congrArg (move ((axes P).n^6)) z
      rw [StringLaw.conjugate,T.simple_reversal C,T.simple_reversal D,
        T.action_six Positive.sum.property.1] at e
      exact e
    exact z
  constructor
  · exact fun b => test (K := K) (P.axis C) (P.axis D) b
      (cross P (i := C) (j := D) (by intro h; cases h) b)
      ((all b).trans (T.left b).symm)
  intro b
  exact test (K := K) (P.axis D) (P.axis C) b
    (cross P (i := D) (j := C) (by intro h; cases h) b)
    ((commutator_comm _ _).trans ((all b).trans (T.right b).symm))

end Data

end QIso.Supplement.TwoLengths
