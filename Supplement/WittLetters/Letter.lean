import Supplement.WittLetters.Smaller

/-!
# Recovering the letters from point stabilizers

An automorphic image of a point stabilizer has a unique fixed point.
The argument constructing the action only needs this property.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

def Recognized (G : Type v) (X : Type u) [Group G] [MulAction G X] : Prop :=
  ∀ (a : MulAut G) (x : X), ∃! y : X, y ∈ Fix (a • stabilizer G x) X

namespace Action
variable (D : Action G X)
include D
variable [Finite G] [Finite X] [FaithfulSMul G X]

theorem recognized : Recognized G X := by
  intro a x
  letI := D.transitive
  have p := (stabilizer G x).index_mul_card
  rw [index_stabilizer_of_transitive,←aut_card a] at p
  let K := a • stabilizer G x
  change Nat.card X * Nat.card K = Nat.card G at p
  rcases D.sizes with ⟨s,h⟩|⟨s,h⟩
  · exact D.smaller s (by change Nat.card K = _; rw [s,h] at p; omega)
  rw [s,h] at p
  have e : Nat.card K = 10200960 := by omega
  have b : 23 ∣ Nat.card K := by rw [e]; decide
  obtain ⟨y,t⟩ := D.proper (by rw [e]; decide) b (by
    intro k
    rw [k,card_top,h] at e
    omega)
  have l := lonely D.size.2 b
  exact ⟨y,t,fun z m => (Set.ncard_le_one (Set.toFinite _)).mp l z m y t⟩

end Action

namespace Recognized
variable (R : Recognized G X)

def letter (a : MulAut G) (x : X) : X := (R a x).exists.choose

theorem matching (a : MulAut G) (x y : X) :
    R.letter a x = y ↔ ∀ g : G, g • x = x → a g • y = y := by
  have h : R.letter a x ∈ Fix (a • stabilizer G x) X := (R a x).exists.choose_spec
  constructor
  · rintro rfl g e
    exact h ⟨a g,aut_mem.mpr (mem_stabilizer_iff.mpr e)⟩
  intro u
  apply (R a x).unique h
  rw [fixed_iff]
  rintro _ ⟨g,b,rfl⟩
  exact mem_stabilizer_iff.mpr (u g (mem_stabilizer_iff.mp b))

end Recognized

end QIso.Supplement.Witt
