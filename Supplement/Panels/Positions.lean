import Supplement.Panels.Action
import Supplement.Panels.Panel

/-!
# Relative positions of two Sylow subgroups

Choose representatives under the normalizer of U. A nonidentity
position contains a negative simple root. The chosen long element
preserves the set of representatives and interchanges U and V.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Panels
open Subgroup Equiv Hexagon
universe u v
variable {I : Type u} {K : I → Type v} [∀ i, Field (K i)] {G : Type v} [Group G]

structure Chambers (P : Frame I K G) (p : ℕ) where
  plus : Sylow p G
  long : G
  flip : Perm I
  disjoint : plus.toSubgroup ⊓ move long plus.toSubgroup = ⊥
  exchange : move long (move long plus.toSubgroup) = plus.toSubgroup
  positive : ∀ i, P.pos i ≤ plus.toSubgroup
  opposite : ∀ i, move long (P.pos i) = P.neg (flip i)
  diagonal : ∀ i, ∀ a : (K i)ˣ, (P.axis i).scale a ∈ plus.toSubgroup.normalizer
  fold : ∀ i, ∀ b ∈ plus.toSubgroup.normalizer, ∃ t : K i, ∃ c ∈ plus.toSubgroup.normalizer,
    b * (P.axis i).s = (P.axis i).X t * (P.axis i).s * c
  positions : Set (Subgroup G)
  cover : ∀ g : G, ∃ b ∈ plus.toSubgroup.normalizer,
    move (b*g) plus.toSubgroup ∈ positions
  reverse : ∀ H ∈ positions, move long H ∈ positions
  descent : ∀ H ∈ positions, H ≠ plus.toSubgroup → ∃ i, P.neg i ≤ H

namespace Chambers
variable {P : Frame I K G} {p : ℕ} (D : Chambers P p)

abbrev U := D.plus.toSubgroup
abbrev V := move D.long D.U
abbrev B := D.U.normalizer
abbrev both := Opposition.orderedPair D.U D.V

theorem negative (i : I) : P.neg i ≤ D.V := by
  obtain ⟨j,rfl⟩ := D.flip.surjective i
  rw [←D.opposite]
  exact move_le _ (D.positive j)

theorem panel (i : I) : Panel (P.axis i) D.B :=
  ⟨(D.positive i).trans le_normalizer,D.diagonal i,D.fold i⟩

theorem has_negative {g : G} (n : g ∉ D.B) :
    ∃ b ∈ D.B, ∃ i, P.neg i ≤ move (b*g) D.U := by
  obtain ⟨b,m,h⟩ := D.cover g
  exact ⟨b,m,D.descent _ h fun e => n ((D.B.mul_mem_cancel_left m).mp (move_iff.mp e))⟩

variable [Finite G]

theorem nontrivial (i : I) : 1 < Nat.card (P.neg i) := by
  haveI : Finite (K i) := Finite.of_injective (P.axis i).Y (P.axis i).opposite_inj
  rw [Frame.neg,Axis.neg_card]
  exact Finite.one_lt_card

theorem unique_opposite {H : Subgroup G} (m : H ∈ D.positions) (n : D.U ⊓ H = ⊥) :
    H = D.V := by
  have l : D.V ⊓ move D.long H = ⊥ := by
    unfold V move
    rw [←aut_inf,n,Subgroup.smul_bot]
  have k : move D.long H = D.U := by
    by_contra e
    obtain ⟨i,t⟩ := D.descent _ (D.reverse _ m) e
    have b : P.neg i = ⊥ := eq_bot_iff.mpr ((le_inf (D.negative i) t).trans_eq l)
    exact (nontrivial (P := P) i).ne (card_eq_one.mpr b).symm
  exact smul_left_cancel (MulAut.conj D.long) (show move D.long H = move D.long D.V
    from k.trans D.exchange.symm)

end Chambers

end QIso.Supplement.Panels
