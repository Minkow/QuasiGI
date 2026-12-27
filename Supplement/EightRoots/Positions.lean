import Supplement.EightRoots.Cover
import Supplement.EightRoots.Opposition

/-!
# Identifying the two extreme positions

An element normalizing the positive group has length zero.
Disjointness characterizes length eight. The cover suffices for
both statements, without uniqueness of the other cells.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F}

namespace Link
variable (P : Link S G)

theorem nontrivial [Finite F] (i : Bool) : 1 < Nat.card (P.pos i) := by
  rw [P.pos_size]
  split
  · exact Finite.one_lt_card
  exact (show 1 < Nat.card F from Finite.one_lt_card).trans_le
    (Nat.le_self_pow (by decide) _)

end Link

namespace Link.Intervals
variable {P : Link S G} (D : P.Intervals) [Finite F] [Finite G]
include D

theorem shifted (g : G) :
    ∃ b ∈ P.borel, ∃ i j, j ≤ 8 ∧ move (b*g) P.U = move (P.word i j) P.U := by
  obtain ⟨i,j,k,u,h,v,t,rfl⟩ := D.cover g
  refine ⟨_,P.borel.inv_mem h,i,j,k,?_⟩
  rw [←mul_assoc,inv_mul_cancel_left,move_mul,move_iff.mpr (P.borel_le t)]

theorem descent_of_outside {g : G} (m : g ∉ P.borel) :
    ∃ b ∈ P.borel, ∃ i, P.neg i ≤ move (b*g) P.U := by
  obtain ⟨i,j,k,u,h,v,t,rfl⟩ := D.cover g
  cases j with
  | zero =>
    rw [P.empty,mul_one] at m
    exact (m (P.borel.mul_mem h t)).elim
  | succ j =>
    refine ⟨_,P.borel.inv_mem h,i,?_⟩
    rw [←mul_assoc,inv_mul_cancel_left,move_mul,move_iff.mpr (P.borel_le t)]
    exact D.descent i k

theorem normalizer : P.U.normalizer = P.borel := by
  apply le_antisymm _ P.borel_le
  intro g h
  by_contra m
  obtain ⟨b,t,i,l⟩ := D.descent_of_outside m
  rw [move_iff.mpr (P.U.normalizer.mul_mem (P.borel_le t) h)] at l
  have a : P.pos i = ⊥ := by
    simpa only [inf_eq_left.mpr (D.pos_le i)] using P.separate_pos i D.primary l
  exact (P.nontrivial i).ne (card_eq_one.mpr a).symm

theorem position {g : G} (s : P.U ⊓ move g P.U = ⊥) :
    ∃ b ∈ P.U.normalizer, move g P.U = move b P.V := by
  obtain ⟨b,t,i,j,k,v⟩ := D.shifted g
  have d : P.U ⊓ move (P.word i j) P.U = ⊥ := by
    rw [←v,move_mul]
    have y : move b P.U ⊓ move b (move g P.U) = ⊥ := by
      rw [←show move b (P.U ⊓ move g P.U) = move b P.U ⊓ move b (move g P.U) from
        aut_inf _ _ _,s,move,Subgroup.smul_bot]
    rwa [move_iff.mpr (P.borel_le t)] at y
  have q : j = 8 := by
    refine k.eq_or_lt.resolve_right fun l => ?_
    have y : P.pos (!i) ≤ move (P.word i j) P.U := by
      simpa only [Bool.not_not] using D.ascent (!i) l
    have a : P.pos (!i) = ⊥ :=
      eq_bot_iff.mpr ((le_inf (D.pos_le _) y).trans_eq d)
    exact (P.nontrivial _).ne (card_eq_one.mpr a).symm
  rw [q,D.complete,move_mul] at v
  refine ⟨b⁻¹,P.U.normalizer.inv_mem (P.borel_le t),?_⟩
  rw [Link.V,←v,move_inv]

end Link.Intervals

end QIso.Supplement.Octagon
