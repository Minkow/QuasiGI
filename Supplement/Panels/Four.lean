import Supplement.Panels.Outer

/-!
# At most four simple positions

The entire permutation action is solvable in this range. No
assumption about adjacency, graph symmetries or coincidence
of the root fields is needed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Panels
open Subgroup Equiv Hexagon
universe u v
variable {I : Type u} {K : I → Type v} [∀ i, Field (K i)] {G : Type v} [Group G]
  {P : Frame I K G} {p : ℕ}

namespace Frame.Permutes
variable {A : Subgroup (MulAut G)} (w : P.Permutes A) [∀ i, Finite (K i)]
include w

theorem four_solvable [Finite I] (h : Nat.card I ≤ 4) : IsSolvable A := by
  letI : IsSolvable w.action.ker := ⟨2,w.metabelian⟩
  letI := RankOne.perm h
  apply solvable_of_ker_le_range w.action.ker.subtype w.action
  rw [Subgroup.range_subtype]

theorem four_bound [Fintype I] (h : Nat.card I ≤ 4) (p : ℕ) [Fact p.Prime]
    [∀ i, Algebra (ZMod p) (K i)] : Nat.card A ≤ (∏ i, Nat.card (K i))^2 := by
  apply w.by_factorial h (by rw [Nat.card_eq_fintype_card]) _ p
  rw [index_ker]
  exact w.action.range.card_le_card_group.trans_eq Nat.card_perm

end Frame.Permutes

namespace Chambers
variable (D : Chambers P p) [Finite G] [Fact p.Prime]

theorem four_labels [Fintype I] (h : Nat.card I ≤ 4) :
    Nat.card D.both ≤ (∏ i, Nat.card (K i))^2 := by
  letI : ∀ i, Finite (K i) := fun i => Finite.of_injective _ (P.axis i).inj
  letI : ∀ i, CharP (K i) p := D.prime
  letI : ∀ i, Algebra (ZMod p) (K i) := fun i => ZMod.algebra (K i) p
  exact D.permutes.four_bound h p

include D

theorem four_outer (h : Nat.card I ≤ 4) : IsSolvable (Factors.Out G) := by
  letI : Finite I := Finite.of_injective _ P.pos_injective
  letI : ∀ i, Finite (K i) := fun i => Finite.of_injective _ (P.axis i).inj
  letI := D.permutes.four_solvable h
  exact Opposition.outer D.align

theorem four_square (h : Nat.card I ≤ 4) : Nat.card (MulAut G) ≤ Nat.card G^2 := by
  letI : Finite I := Finite.of_injective _ P.pos_injective
  letI := Fintype.ofFinite I
  exact D.square_of_labels ((D.four_labels h).trans
    (Nat.pow_le_pow_left (P.order_in D.positive) 2))

end Chambers

end QIso.Supplement.Panels
