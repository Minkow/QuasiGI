import Supplement.Chamber.Scalars
import Supplement.Gallery.Test

/-!
# Solvability of the outer group

The first derived subgroup preserves all four root groups, the
second acts on the two positive groups by scalars, and the third
is trivial. Passing to the outer group only uses the alignment of
opposite Sylow subgroups.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup MulAction
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
variable [Algebra F K] {L : Edge F K} {C : Coroots L G}

namespace Gallery
variable (D : Gallery C) [Finite G]

variable [Finite K] [Finite F] (size : 2 < Nat.card K)
include size

theorem scalar_step : derivedSeries D.both 2 ≤
    (C.left.scalars ⊓ C.right.scalars).comap D.both.subtype := by
  obtain ⟨p,hp⟩ := CharP.exists F
  letI : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  letI := extend_char F K p
  letI := ZMod.algebra K p
  letI := ZMod.algebra F p
  rw [derivedSeries_succ]
  apply Subgroup.commutator_le.mpr
  intro a h b k
  have i := D.signs_fixed size h
  have j := D.signs_fixed size k
  obtain ⟨u,σ,x⟩ := D.left_label p i
  obtain ⟨v,τ,y⟩ := D.left_label p j
  obtain ⟨r,α,z⟩ := D.right_label p i
  obtain ⟨s,β,t⟩ := D.right_label p j
  exact ⟨C.left.commutator_scalar x y,C.right.commutator_scalar z t⟩

theorem stabilizer_solvable : IsSolvable D.both := by
  refine ⟨3,eq_bot_iff.mpr ?_⟩
  rw [derivedSeries_succ]
  apply Subgroup.commutator_le.mpr
  intro a m b n
  have h : derivedSeries D.both 2 ≤ D.oriented :=
    (derivedSeries_antitone D.both (by decide : 1 ≤ 2)).trans (D.signs_fixed size)
  have u := D.scalar_step size m
  have v := D.scalar_step size n
  apply Subgroup.mem_bot.mpr
  apply commutatorElement_eq_one_iff_mul_comm.mpr
  exact D.determined (D.oriented.mul_mem (h m) (h n)) (D.oriented.mul_mem (h n) (h m))
    (C.left.scalar_commute u.1 v.1) (C.right.scalar_commute u.2 v.2)

include D in
theorem solvable : IsSolvable (Factors.Out G) := by
  letI := D.stabilizer_solvable size
  exact D.outer

end Gallery

theorem Covered.solvable [Finite G] (h : Covered G) : IsSolvable (Factors.Out G) := by
  obtain ⟨K,F,_,_,_,_,_,L,C,s,⟨D⟩⟩ := h
  exact D.solvable s

end QIso.Supplement.Hexagon
