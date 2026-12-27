import Supplement.Gallery.Order

/-!
# The positive normalizer and the opposite chamber

Each nonempty reduced word introduces a negative simple root.
Each word of length less than six retains a positive simple root.
The former test identifies the normalizer. The latter identifies
the conjugates disjoint from the positive subgroup.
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

theorem has_negative {g : G} (n : g ∉ D.B) :
    ∃ b ∈ D.B, ∃ i, C.neg i ≤ move (b*g) D.U := by
  obtain ⟨i,j,h,c⟩ := D.cover g
  cases j with
  | zero => rw [C.empty,D.initial] at c; exact (n c).elim
  | succ j =>
    obtain ⟨u,k,v,l,rfl⟩ := c
    refine ⟨u⁻¹,D.B.inv_mem k,i,?_⟩
    rw [←mul_assoc,inv_mul_cancel_left,move_mul,move_iff.mpr (D.b_norm l)]
    exact D.descent i h

omit [Finite G] in
theorem neg_large [Finite K] [Finite F] (i : Bool) : 1 < Nat.card (C.neg i) := by
  rw [C.neg_size,C.pos_size]
  split <;> exact Finite.one_lt_card

theorem normalizer : D.U.normalizer = D.B := by
  apply le_antisymm _ D.b_norm
  intro g m
  by_contra n
  obtain ⟨b,k,i,e⟩ := D.has_negative n
  rw [move_iff.mpr (D.U.normalizer.mul_mem (D.b_norm k) m)] at e
  have t := D.signs i
  rw [inf_eq_right.mpr e] at t
  have d := C.neg_size i
  rw [card_eq_one.mpr t] at d
  letI := C.pos_nontrivial i
  exact (Finite.one_lt_card (α := C.pos i)).ne d

theorem opposite_cell {g : G} (h : D.U ⊓ move g D.U = ⊥) : g ∈ D.cell C.longest := by
  obtain ⟨i,j,m,c⟩ := D.cover g
  rcases m.eq_or_lt with rfl|l
  · rwa [D.cap] at c
  obtain ⟨u,k,v,t,rfl⟩ := c
  rw [move_mul,move_mul,move_iff.mpr (D.b_norm t)] at h
  have y : C.pos (!i) ≤ move (C.word i j) D.U := by
    simpa only [Bool.not_not] using D.ascent (!i) j l
  have z : move u (C.pos (!i)) ≤ D.U ⊓ move u (move (C.word i j) D.U) := by
    have q := move_le u (D.roots (!i))
    rw [move_iff.mpr (D.b_norm k)] at q
    exact le_inf q (move_le _ y)
  rw [h,le_bot_iff] at z
  letI := C.pos_nontrivial (!i)
  have b := card_eq_one.mpr z
  rw [move_card] at b
  exact ((Finite.one_lt_card (α := C.pos (!i))).ne b.symm).elim

theorem opposite_move {g : G} (h : D.U ⊓ move g D.U = ⊥) :
    ∃ b ∈ D.B, move g D.U = move b D.V := by
  obtain ⟨b,t,v,m,rfl⟩ := D.opposite_cell h
  exact ⟨b,t,by rw [move_mul,move_iff.mpr (D.b_norm m),move_mul];rfl⟩

end Gallery

end QIso.Supplement.Hexagon
