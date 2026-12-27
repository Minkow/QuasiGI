import Supplement.TwoLengths.Labels

/-!
# Two small faces of the positive cone

Outside the simple roots the face supported on C and D
contains a single vector. The face supported on A and D
contains none. The proofs use the norm and signs.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node
namespace Positive

def high := Finset.univ.filter fun x : Positive => 1 < height x

theorem mem {x : Positive} : x ∈ high ↔ 1 < height x := by simp [high]

theorem unit (i : Node) : height (simple i) = 1 := by cases i <;> rfl

def sum : Positive := ⟨⟨0,0,1,1⟩,by norm_num [V.pos,V.root,V.short,V.norm,V.positive]⟩

theorem top : sum ∈ high := mem.mpr (by change (1:ℕ) < 2; exact Nat.lt_succ_self _)

theorem large {x : Positive} (h : x ∈ high) :
    2 ≤ x.val.a + x.val.b + x.val.c + x.val.d := by
  have t := mem.mp h
  simp only [height,V.ht] at t
  omega

theorem limited (x : Positive) : x.val.norm ≤ 2 := by
  rcases x.property.1 with h|⟨h,_⟩
  · exact h.le.trans (by decide : (1:ℤ) ≤ 2)
  exact h.le

theorem separate {x : Positive} (m : x ∈ high) : x.val.b ≠ 0 ∨ x.val.c ≠ 0 := by
  by_contra! h
  have k := limited x
  rw [V.norm,h.1,h.2] at k
  have t := large m
  have b : 2 ≤ x.val.a + x.val.d := by omega
  nlinarith only [k,sq_nonneg (2*x.val.a-x.val.d),show 4 ≤ (x.val.a+x.val.d)^2 by nlinarith]

theorem edge {x : Positive} (m : x ∈ high) (n : x ≠ sum) : x.val.a ≠ 0 ∨ x.val.b ≠ 0 := by
  by_contra! h
  have k := limited x
  rw [V.norm,h.1,h.2] at k
  have t := large m
  obtain ⟨_,_,u,v⟩ := x.property.2
  have g : x.val.c ≤ 1 := by
    by_contra b
    have t : 2 ≤ x.val.c := by omega
    nlinarith [sq_nonneg (2*x.val.d-x.val.c)]
  have f : x.val.d ≤ 1 := by
    by_contra b
    have t : 2 ≤ x.val.d := by omega
    nlinarith [sq_nonneg (2*x.val.c-x.val.d)]
  apply n
  apply Subtype.ext
  change x.val = V.mk 0 0 1 1
  ext <;> dsimp only <;> omega

end Positive

end QIso.Supplement.TwoLengths
