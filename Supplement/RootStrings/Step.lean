import Supplement.RootStrings.Trim
import Supplement.Gallery.Intersection

/-!
# An exact index at a single ascent

Before reflection the intersection contains the positive simple
root. After reflection it contains no first coordinate. The
remaining intersection is carried isomorphically across.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open MulAction

variable [Algebra F K] {L : Edge F K} {C : Coroots L G}
namespace Relations
variable (R : Relations C) [Finite G] [Finite K] [Finite F]
include R

theorem multiplied (i : Bool) {W : Subgroup G} (b : C.pos i ≤ W) :
    Nat.card (C.tail true 0 ⊓ W : Subgroup G) =
      Nat.card (C.tail i 1 ⊓ W : Subgroup G) * Nat.card (C.pos i) := by
  have k : C.pos i ≤ C.tail true 0 := by
    rw [←R.positive i]
    exact C.in_tail (j := 0) le_rfl (by decide)
  have n : C.tail i 1 ≤ C.tail true 0 := by
    rw [←R.positive i]
    exact C.decreasing i (by decide)
  apply Gallery.product_card (inf_le_inf_right W n) (le_inf k b)
  · exact fun _ m r => R.first_unique (ringChar F) i m.1 r
  rintro x ⟨m,h⟩
  rw [←R.positive i] at m
  obtain ⟨v,t,r,y,e⟩ := R.collect i (by decide : 0 < 6) m
  rw [←e] at h
  exact ⟨v,⟨t,(W.mul_mem_cancel_right (b y)).mp h⟩,r,y,e⟩

theorem advance (p : ℕ) [CharP F p] (i : Bool) {W : Subgroup G}
    (u : IsPGroup p W) (b : C.pos i ≤ W) :
    Nat.card (C.tail true 0 ⊓ W : Subgroup G) =
      Nat.card (C.tail true 0 ⊓ move (C.turn i) W : Subgroup G) * Nat.card (C.pos i) := by
  have t : C.neg i ≤ move (C.turn i) W := by rw [←C.swap]; exact move_le _ b
  have h : IsPGroup p (move (C.turn i) W) := u.map (MulAut.conj (C.turn i)).toMonoidHom
  have m : C.tail i 1 ≤ C.tail true 0 := by
    rw [←R.positive i]
    exact C.decreasing i (by decide)
  have e : C.tail true 0 ⊓ move (C.turn i) W = move (C.turn i) (C.tail i 1 ⊓ W) := by
    rw [show move (C.turn i) (C.tail i 1 ⊓ W) =
      move (C.turn i) (C.tail i 1) ⊓ move (C.turn i) W from aut_inf _ _ _,
      move_iff.mpr (R.stable i)]
    exact le_antisymm (le_inf (R.trim p i h t) inf_le_right) (inf_le_inf_right _ m)
  rw [e,move_card,R.multiplied i b]

def overlap (C : Coroots L G) (i : Bool) (j : ℕ) :=
  C.tail true 0 ⊓ move (C.word i j) (C.tail true 0)

theorem step (i : Bool) {j : ℕ} (h : j < 6) :
    Nat.card (overlap C (!i) j) = Nat.card (overlap C i (j+1)) * Nat.card (C.pos i) := by
  unfold overlap
  rw [C.step,move_mul]
  exact R.advance (ringChar F) i
    ((R.power (ringChar F) true 0 (by decide)).map (MulAut.conj (C.word (!i) j)).toMonoidHom)
    (R.ascent i j h)

end Relations

end QIso.Supplement.Hexagon
