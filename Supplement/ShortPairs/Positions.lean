import Supplement.ShortPairs.Plane
import Supplement.RootCone.Signs

/-!
# The three complementary short pairs

Permuting the three transverse coordinates suffices.
Opposite grade-one roots must have the same length, so
the long pairs do not interact with the short pairs.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node

namespace V

theorem act_length (l : List Node) (x : V) : (act l x).norm = x.norm := by
  induction l with
  | nil => rfl
  | cons i l h => rw [step,length,h]

theorem unlike {x y : V} (a : x.Layer) (b : y.Layer) (i : x.norm = 2) (j : y.norm = 1) :
    ¬ Opposite x y := by
  rintro ⟨e,f,g⟩
  have h := x.orthogonal
  have k := y.orthogonal
  rw [a.first,i,e,f,g,neg_sq,neg_sq,neg_sq] at h
  rw [b.first,j] at k
  omega

end V

namespace ShortPair
open V

inductive Slot
  | last | middle | first
  deriving DecidableEq, Fintype

theorem card : Nat.card Slot = 3 := by
  have t : (Finset.univ : Finset Slot) = {.last,.middle,.first} := by
    ext i
    cases i <;> simp
  rw [Nat.card_eq_fintype_card,←Finset.card_univ,t]
  simp

def word : Slot → List Node
  | .last => []
  | .middle => [C]
  | .first => [D,C]

theorem allowed (i : Slot) : Levi (word i) := by cases i <;> simp [Levi,word]

def left (i : Slot) := act (word i) shortMinus
def right (i : Slot) := act (word i) shortPlus

theorem x (i : Slot) : (left i).Layer := minus_layer.levi (allowed i)
theorem y (i : Slot) : (right i).Layer := plus_layer.levi (allowed i)

theorem left_sum (i : Slot) : (left i).u + (left i).v + (left i).w = -1 := by
  cases i <;> rfl

theorem right_sum (i : Slot) : (right i).u + (right i).v + (right i).w = 1 := by
  cases i <;> rfl

theorem away (i j : Slot) : ¬Opposite (left i) (left j) := by
  rintro ⟨a,b,c⟩
  have h := left_sum i
  have k := left_sum j
  omega

theorem apart (i j : Slot) : ¬Opposite (right i) (right j) := by
  rintro ⟨a,b,c⟩
  have h := right_sum i
  have k := right_sum j
  omega

def read (u v : ℤ) : Slot := if u = 1 then .first else if v = 1 then .middle else .last

theorem read_left (i : Slot) : read (-(left i).u) (-(left i).v) = i := by cases i <;> rfl
theorem read_right (i : Slot) : read (right i).u (right i).v = i := by cases i <;> rfl

theorem match_index {i j : Slot} (h : Opposite (left i) (right j)) : i = j := by
  have k := read_left i
  rw [h.1,h.2.1,neg_neg,neg_neg,read_right] at k
  exact k.symm

end ShortPair

end QIso.Supplement.TwoLengths
