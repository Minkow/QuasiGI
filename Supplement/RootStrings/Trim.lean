import Supplement.RootStrings.Products

/-!
# An opposite simple root removes the entire first coordinate

Let H be a p-subgroup containing the opposite simple root.
The first positive root and its opposite normalize the remaining
tail M. The product M(H ∩ N(M)) is a p-group, so it contains
no nontrivial element of the first positive root.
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
variable (R : Relations C) [Finite G]
include R

theorem radical (i : Bool) : C.tail true 0 ≤ (C.tail i 1).normalizer := by
  rw [←R.positive i,C.peel i (by decide : 0 < 6)]
  exact sup_le le_normalizer (R.normalizes i 0)

theorem opposite_normalizes (i : Bool) : C.neg i ≤ (C.tail i 1).normalizer := by
  have b := move_le (C.turn i) (R.normalizes i 0)
  have t : C.turn i ∈ (C.tail i 1).normalizer.normalizer := le_normalizer (R.stable i)
  rw [C.first,C.swap,move_iff.mpr t] at b
  exact b

variable [Finite K] [Finite F]

theorem trim (p : ℕ) [CharP F p] (i : Bool) {H : Subgroup G} (h : IsPGroup p H)
    (b : C.neg i ≤ H) : C.tail true 0 ⊓ H ≤ C.tail i 1 := by
  let M := C.tail i 1
  let J := M ⊔ (H ⊓ M.normalizer)
  have g : IsPGroup p J := (R.power p i 1 (by decide)).to_sup_of_normal_left'
    (h.to_le inf_le_left) inf_le_right
  have j : C.neg i ≤ J := (le_inf b (R.opposite_normalizes i)).trans le_sup_right
  rintro x ⟨m,t⟩
  have r : x ∈ J :=
    (show H ⊓ M.normalizer ≤ J from le_sup_right) ⟨t,R.radical i m⟩
  rw [←R.positive i] at m
  obtain ⟨v,a,z,k,e⟩ := R.collect i (by decide : 0 < 6) m
  have s : z ∈ J := by
    rw [←e] at r
    exact (J.mul_mem_cancel_left ((show M ≤ J from le_sup_left) a)).mp r
  have l : z = 1 := mem_bot.mp
    ((le_of_eq (C.separates p i g j)) (show z ∈ C.pos i ⊓ J from ⟨k,s⟩))
  rwa [←e,l,mul_one]

theorem first_unique (p : ℕ) [CharP F p] (i : Bool) {x : G}
    (a : x ∈ C.tail i 1) (b : x ∈ C.pos i) : x = 1 := by
  let W := move (C.turn i) (C.tail i 0)
  have g : IsPGroup p W := (R.power p i 0 (by decide)).map (MulAut.conj (C.turn i)).toMonoidHom
  have y : C.neg i ≤ W := by
    rw [←C.swap]
    exact move_le _ (C.in_tail (i := i) (j := 0) le_rfl (by decide))
  have m := move_le (C.turn i) (C.decreasing i (by decide : 0 ≤ 1))
  rw [move_iff.mpr (R.stable i)] at m
  exact mem_bot.mp ((le_of_eq (C.separates p i g y)) (show x ∈ C.pos i ⊓ W from ⟨b,m a⟩))

end Relations

end QIso.Supplement.Hexagon
