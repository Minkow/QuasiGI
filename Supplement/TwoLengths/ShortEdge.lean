import Supplement.TwoLengths.Slice

/-!
# Simple commutator bounds from the height condition

On one face every higher group stays positive. On the
neighboring pair exactly one factor can occur.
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
variable {P : Frame F K G} (T : Data P) (h : Multipliers P)
  [Finite G] [IsSimpleGroup G] [Finite F] [Finite K] (p : ℕ) [CharP F p] [CharP K p]

include T h p

theorem far_commute : ⁅P.pos A,P.pos D⁆ = ⊥ := by
  have a := T.moved_high h T.far_pos.1 T.far_pos.2
  have b : move (far P) ⁅P.pos A,P.pos D⁆ ≤ (T.chart h).U := by
    apply (move_le _ (T.high h A D)).trans
    refine (T.chart h).move_block _ ?_
    intro x m
    change move (far P) (T.U x.val) ≤ _
    rw [T.action_far x.property.1]
    exact (T.chart h).root ⟨_,V.far m⟩
  have e := eq_bot_iff.mpr ((le_inf b a).trans_eq (T.disjoint h p))
  apply smul_left_cancel (MulAut.conj (far P))
  rwa [Subgroup.smul_bot]

theorem short_le : ⁅P.pos C,P.pos D⁆ ≤ T.U Positive.sum.val := by
  letI : DecidableEq Positive := Classical.typeDecidableEq Positive
  let E := T.chart h
  let L := E.block (Positive.high.erase Positive.sum)
  have a := T.moved_high h T.near_pos.1 T.near_pos.2
  have b : move (near P) L ≤ E.U := by
    apply E.move_block
    intro x m
    obtain ⟨n,u⟩ := Finset.mem_erase.mp m
    change move (near P) (T.U x.val) ≤ _
    rw [T.action_near x.property.1]
    exact E.root ⟨_,V.near u n⟩
  have t : move (near P) (T.U Positive.sum.val) ≤ T.opposite h :=
    T.near_sum.le.trans (T.negative h Positive.sum)
  have c : ⁅P.pos C,P.pos D⁆ ≤ T.U Positive.sum.val ⊔ L :=
    (T.high h C D).trans_eq (E.remove Positive.top)
  exact strip c
    (E.normal_tail (T.after h) Positive.top) b t a (T.disjoint h p)

end Data

end QIso.Supplement.TwoLengths
