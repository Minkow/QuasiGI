import Supplement.Gallery.CellSize

/-!
# Sum of the two gallery counts

Group lengths 2j and 2j+1 together. The empty gallery occurs
once and the braid relation identifies the two longest cells.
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

def band (j : ℕ) : Set G := {x | ∃ i k, k < 2*j ∧ x ∈ D.cell (C.word i k)}

def pairCells (k : ℕ) := D.cell (C.word true k) ∪ D.cell (C.word false k)

omit [Finite G] in
theorem pair_bound (k : ℕ) :
    (D.pairCells k).ncard ≤ (D.cell (C.word true k)).ncard +
      (D.cell (C.word false k)).ncard := Set.ncard_union_le _ _

theorem even_bound (j : ℕ) : (D.pairCells (2*j)).ncard ≤
    2 * ((Nat.card K * Nat.card F)^j * Nat.card D.B) := by
  conv_rhs => rw [two_mul]
  exact (D.pair_bound (2*j)).trans (Nat.add_le_add (D.even_size true j) (D.even_size false j))

theorem odd_bound (j : ℕ) : (D.pairCells (2*j+1)).ncard ≤
    (Nat.card K + Nat.card F) * ((Nat.card K * Nat.card F)^j * Nat.card D.B) := by
  rw [add_mul]
  apply (D.pair_bound (2*j+1)).trans
  simpa only [C.pos_size,if_true,if_false,Bool.false_eq_true] using
    Nat.add_le_add (D.odd_size true j) (D.odd_size false j)

omit [Finite G] in
theorem grow (j : ℕ) :
    D.band (j+1) ⊆ D.band j ∪ (D.pairCells (2*j) ∪ D.pairCells (2*j+1)) := by
  rintro x ⟨i,k,t,h⟩
  by_cases m : k < 2*j
  · exact Or.inl ⟨i,k,m,h⟩
  have b : x ∈ D.pairCells k := by
    cases i
    · exact Or.inr h
    exact Or.inl h
  right
  rcases show k = 2*j ∨ k = 2*j+1 by omega with e|e
  · exact Or.inl (e ▸ b)
  exact Or.inr (e ▸ b)

theorem start : (D.band 1).ncard ≤
    Nat.card D.B + (Nat.card K + Nat.card F) * Nat.card D.B := by
  have h : D.band 1 ⊆ (D.B : Set G) ∪ D.pairCells 1 := by
    rintro x ⟨i,j,b,m⟩
    rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
    · rw [C.empty,D.initial] at m
      exact Or.inl m
    right
    cases i
    · exact Or.inr m
    exact Or.inl m
  apply ((Set.ncard_le_ncard h).trans (Set.ncard_union_le _ _)).trans
  exact Nat.add_le_add le_rfl (by simpa using D.odd_bound 0)

theorem grow_bound (j : ℕ) : (D.band (j+1)).ncard ≤ (D.band j).ncard +
    (2 + (Nat.card K + Nat.card F)) * ((Nat.card K * Nat.card F)^j * Nat.card D.B) := by
  rw [add_mul]
  apply ((Set.ncard_le_ncard (D.grow j)).trans (Set.ncard_union_le _ _)).trans
  exact Nat.add_le_add le_rfl ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add (D.even_bound j) (D.odd_bound j)))

include D in
theorem atlas_size : Nat.card G ≤
    ((1+Nat.card K) * (1+Nat.card F) * (1+Nat.card K * Nat.card F+
      (Nat.card K * Nat.card F)^2)) * Nat.card D.B := by
  have h : Set.univ ⊆ D.band 3 ∪ D.cell (C.word true (2*3)) := by
    intro x _
    obtain ⟨i,j,t,m⟩ := D.cover x
    rcases t.eq_or_lt with rfl|b
    · rw [D.cap] at m
      exact Or.inr m
    exact Or.inl ⟨i,j,b,m⟩
  have r := (Set.ncard_le_ncard h).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_univ] at r
  have a := (D.grow_bound 1).trans (Nat.add_le_add D.start le_rfl)
  have b := (D.grow_bound 2).trans (Nat.add_le_add a le_rfl)
  exact (r.trans (Nat.add_le_add b (D.even_size true 3))).trans (le_of_eq (by ring))

end Gallery

end QIso.Supplement.Hexagon
