import Supplement.WittLetters.Letter

/-!
# The action of automorphisms on recognized points

Composition and the action of inner automorphisms follow from
uniqueness. Faithfulness descends from the original action.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

namespace Recognized
variable (R : Recognized G X)

theorem identity (x : X) : R.letter 1 x = x := (R.matching _ _ _).mpr fun _ h => h

theorem composite (a b : MulAut G) (x : X) :
    R.letter (a*b) x = R.letter a (R.letter b x) :=
  (R.matching _ _ _).mpr fun g h =>
    (R.matching a _ _).mp rfl (b g) ((R.matching b _ _).mp rfl g h)

theorem inner (g : G) (x : X) : R.letter (MulAut.conj g) x = g • x := by
  apply (R.matching _ _ _).mpr
  intro h e
  rw [MulAut.conj_apply,mul_smul,inv_smul_smul,mul_smul,e]

def letters : MulAut G →* Perm X where
  toFun a := {
    toFun := R.letter a
    invFun := R.letter a⁻¹
    left_inv := fun x => by rw [←R.composite,inv_mul_cancel,R.identity]
    right_inv := fun x => by rw [←R.composite,mul_inv_cancel,R.identity] }
  map_one' := Equiv.ext R.identity
  map_mul' a b := Equiv.ext (R.composite a b)

theorem intertwine (a : MulAut G) (g : G) (x : X) :
    R.letters a (g • x) = a g • R.letters a x := by
  have e : a * MulAut.conj g = MulAut.conj (a g) * a := by
    ext y
    simp only [MulAut.mul_apply,MulAut.conj_apply,map_mul,map_inv]
  change R.letter a (g • x) = a g • R.letter a x
  rw [←R.inner,←R.composite,e,R.composite,R.inner]

variable [FaithfulSMul G X]

theorem injective : Function.Injective R.letters := by
  intro a b e
  apply MulEquiv.ext
  intro g
  apply eq_of_smul_eq_smul (α := X)
  intro x
  obtain ⟨y,rfl⟩ := (R.letters b).surjective x
  rw [←R.intertwine,←e,R.intertwine]

include R in
theorem conj_injective : Function.Injective (MulAut.conj : G →* MulAut G) := by
  intro g h e
  exact eq_of_smul_eq_smul fun x : X => by rw [←R.inner,e,R.inner]

end Recognized

end QIso.Supplement.Witt
