import Supplement.Lattice.Form
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith

/-!
# The rank-four lattice with two lengths

Use simple coordinates in path order, starting at the long
end. The coroot coefficient at the short neighbor is twice
the coefficient at the long neighbor. All calculations are
integral.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

inductive Node
  | A | B | C | D
  deriving DecidableEq, Fintype

namespace Node
theorem univ : (Finset.univ : Finset Node) = {A,B,C,D} := by
  ext i
  cases i <;> simp

theorem card : Nat.card Node = 4 := by
  rw [Nat.card_eq_fintype_card,←Finset.card_univ,univ]
  simp

theorem product {M : Type u} [CommMonoid M] (f : Node → M) :
    ∏ i, f i = f A * (f B * (f C * f D)) := by
  rw [univ]
  simp

end Node

@[ext] structure V where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

namespace V
open Node

instance : Neg V := ⟨fun x => ⟨-x.a,-x.b,-x.c,-x.d⟩⟩

def e : Node → V
  | A => ⟨1,0,0,0⟩
  | B => ⟨0,1,0,0⟩
  | C => ⟨0,0,1,0⟩
  | D => ⟨0,0,0,1⟩

def s : Node → V → V
  | A, x => ⟨x.b-x.a,x.b,x.c,x.d⟩
  | B, x => ⟨x.a,x.a+x.c-x.b,x.c,x.d⟩
  | C, x => ⟨x.a,x.b,2*x.b+x.d-x.c,x.d⟩
  | D, x => ⟨x.a,x.b,x.c,x.c-x.d⟩

def norm (x : V) : ℤ :=
  2*x.a^2 + 2*x.b^2 + x.c^2 + x.d^2 - 2*x.a*x.b - 2*x.b*x.c - x.c*x.d

def ht (x : V) := x.a + x.b + x.c + x.d

def positive (x : V) : Prop := 0 ≤ x.a ∧ 0 ≤ x.b ∧ 0 ≤ x.c ∧ 0 ≤ x.d

def short (x : V) : Prop := x.norm = 1
def long (x : V) : Prop := x.norm = 2 ∧ (2:ℤ) ∣ x.c ∧ (2:ℤ) ∣ x.d
def root (x : V) : Prop := x.short ∨ x.long
def pos (x : V) : Prop := x.root ∧ x.positive

theorem signs (x : V) : (-x).norm = x.norm := by
  change (V.mk (-x.a) (-x.b) (-x.c) (-x.d)).norm = _
  unfold norm
  dsimp
  ring

theorem doubled (x : V) :
    4*x.norm = x.d^2 + (2*x.a-x.d)^2 + (2*x.b-2*x.a-x.d)^2 +
      (2*x.c-2*x.b-x.d)^2 := by
  unfold norm
  ring

theorem nonnegative (x : V) : 0 ≤ x.norm := by
  nlinarith only [doubled x,sq_nonneg x.d,sq_nonneg (2*x.a-x.d),
    sq_nonneg (2*x.b-2*x.a-x.d),sq_nonneg (2*x.c-2*x.b-x.d)]

theorem zero {x : V} (n : x.norm = 0) : x.a = 0 ∧ x.b = 0 ∧ x.c = 0 ∧ x.d = 0 := by
  have h := x.doubled
  rw [n] at h
  have u : x.d^2 = 0 ∧ (2*x.a-x.d)^2 = 0 ∧ (2*x.b-2*x.a-x.d)^2 = 0 ∧
      (2*x.c-2*x.b-x.d)^2 = 0 := by
    have := sq_nonneg x.d
    have := sq_nonneg (2*x.a-x.d)
    have := sq_nonneg (2*x.b-2*x.a-x.d)
    have := sq_nonneg (2*x.c-2*x.b-x.d)
    omega
  simp only [sq_eq_zero_iff] at u
  omega

end V

end QIso.Supplement.TwoLengths
