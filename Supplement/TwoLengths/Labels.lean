import Supplement.TwoLengths.Counts
import Supplement.TwoLengths.Rotation

/-!
# Unsigned labels of positive roots

Fix the reflecting index when forgetting the sign.
The induced permutation is involutive and preserves length.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

namespace Positive
open Node

def simple (i : Node) : Positive := ⟨V.e i,V.simple i⟩

def height (x : Positive) := x.val.ht.toNat

def nextLabel (i : Node) (x : Positive) : Positive :=
  if h : x.val = V.e i then x else ⟨V.s i x.val,x.property.reflect h⟩

theorem fixed (i : Node) : nextLabel i (simple i) = simple i := dif_pos rfl

theorem value {x : Positive} {i : Node} (n : x ≠ simple i) :
    (nextLabel i x).val = V.s i x.val := by
  have h : x.val ≠ V.e i := fun e => n (Subtype.ext e)
  rw [nextLabel,dif_neg h]

theorem involution (i : Node) : Function.Involutive (nextLabel i) := by
  intro x
  by_cases e : x = simple i
  · rw [e,fixed,fixed]
  have n : nextLabel i x ≠ simple i := by
    intro a
    have b : V.s i x.val = V.e i := (value e).symm.trans (congrArg Subtype.val a)
    have c := congrArg (V.s i) b
    rw [V.twice,V.pivot] at c
    exact V.not_negative (V.simple i) (c ▸ x.property.2)
  apply Subtype.ext
  rw [value n,value e,V.twice]

def reflect (i : Node) : Equiv.Perm Positive :=
  ⟨nextLabel i,nextLabel i,involution i,involution i⟩

theorem moves {x : Positive} {i : Node} (n : x ≠ simple i) :
    (reflect i x).val = V.s i x.val := value n

theorem preserves (i : Node) (x : Positive) :
    (reflect i x).val.long ↔ x.val.long := by
  by_cases e : x = simple i
  · rw [e,show reflect i (simple i) = simple i from fixed i]
  rw [moves e]
  exact ⟨fun h => (V.twice i x.val) ▸ h.reflect i,fun h => h.reflect i⟩

theorem least (i : Node) (x : Positive) : height (simple i) ≤ height x := by
  have b := V.height_positive x.property
  have h : (V.e i).ht = 1 := by cases i <;> rfl
  unfold height simple
  dsimp only
  rw [h]
  omega

theorem descent (x : Positive) :
    (∃ i, x = simple i) ∨ ∃ i, x ≠ simple i ∧ height (reflect i x) < height x := by
  obtain ⟨i,h⟩ := V.lower x.property
  by_cases e : x = simple i
  · exact Or.inl ⟨i,e⟩
  have k := V.height_positive x.property
  refine Or.inr ⟨i,e,?_⟩
  rw [height,height,moves e]
  omega

end Positive

end QIso.Supplement.TwoLengths
