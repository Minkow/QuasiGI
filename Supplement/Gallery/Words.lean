import Supplement.Gallery.Motion

/-!
# Alternating words in the two simple reflections

True denotes the first simple root, false the second. Words grow
on the left. Their lengths will remain at most six. The two
longest words have the same chamber.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup MulAction
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
variable [Algebra F K] {L : Edge F K} {C : Coroots L G}

namespace Coroots
variable (C : Coroots L G)

def turn : Bool → G
  | true => C.left.s
  | false => C.right.s

def pos : Bool → Subgroup G
  | true => C.left.pos
  | false => C.right.pos

def neg : Bool → Subgroup G
  | true => C.left.negRoot
  | false => C.right.negRoot

def word (i : Bool) : ℕ → G
  | 0 => 1
  | j+1 => C.turn i * word (!i) j

def longest := C.word true 6

@[simp] theorem empty (i : Bool) : C.word i 0 = 1 := rfl

theorem step (i : Bool) (j : ℕ) : C.word i (j+1) = C.turn i * C.word (!i) j := rfl

theorem longest_eq : C.longest = (C.left.s*C.right.s)^3 := by
  simp [longest,word,turn,pow_succ,mul_assoc]

theorem swap (i : Bool) : move (C.turn i) (C.pos i) = C.neg i := by
  cases i
  · exact C.right.swapped
  exact C.left.swapped

theorem pos_size (i : Bool) : Nat.card (C.pos i) = if i then Nat.card K else Nat.card F := by
  cases i
  · exact C.right.pos_card
  exact C.left.pos_card

theorem neg_size (i : Bool) : Nat.card (C.neg i) = Nat.card (C.pos i) := by
  rw [←C.swap,move_card]

theorem pos_nontrivial (i : Bool) : Nontrivial (C.pos i) := by
  cases i
  · exact (Equiv.ofInjective C.right.X C.right.inj).symm.nontrivial
  exact (Equiv.ofInjective C.left.X C.left.inj).symm.nontrivial

theorem turn_normal [Finite G] (i : Bool) : C.turn i ∈ C.t.range.normalizer := by
  apply mem_normalizer_fintype
  rintro _ ⟨x,rfl⟩
  cases i
  · exact ⟨_,(C.right_turn x).symm⟩
  exact ⟨_,(C.left_turn x).symm⟩

theorem word_normal [Finite G] (i : Bool) (j : ℕ) : C.word i j ∈ C.t.range.normalizer := by
  induction j generalizing i with
  | zero => exact one_mem _
  | succ j ih => exact C.t.range.normalizer.mul_mem (C.turn_normal i) (ih (!i))

theorem opposite [Finite G] (i : Bool) : move C.longest (C.pos i) = C.neg i := by
  symm
  apply eq_of_le_of_card_ge _ (by rw [move_card,C.neg_size])
  rw [C.longest_eq]
  cases i
  · rintro _ ⟨x,rfl⟩
    obtain ⟨y,b⟩ := C.right_opposite x
    exact ⟨_,C.right.X_mem y,b⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,b⟩ := C.left_opposite x
  exact ⟨_,C.left.X_mem y,b⟩

end Coroots

end QIso.Supplement.Hexagon
