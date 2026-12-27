import Supplement.MixedPair.Binary

/-!
# The third positive element on a binary edge

The commutator subgroup is a conjugate of the second binary
root group. Thus its only nonidentity element has two descriptions
by turns and a third as a commutator.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.MixedPair
open Hexagon Subgroup SimplyLaced
universe v
variable {F K G : Type v} [Field F] [Field K] [Group G]

open Binary Pin
namespace Edge
variable [Subsingleton Kˣ] {R T : Axis K G} (e : Edge R T)
include e

theorem nontrivial : ⁅R.X 1,T.X 1⁆ ≠ 1 := by
  intro k
  have t : ⁅R.pos,T.pos⁆ = ⊥ := by
    apply eq_bot_iff.mpr
    apply Subgroup.commutator_le.mpr
    intro x m y n
    by_cases a : x = 1
    · rw [a,commutatorElement_one_left]
      exact one_mem _
    by_cases b : y = 1
    · rw [b,commutatorElement_one_right]
      exact one_mem _
    rw [only R m a,only T n b,k]
    exact one_mem _
  have u : move R.s T.pos = ⁅R.pos,T.pos⁆ := (e.swap true).1
  have a : MulAut.conj R.s (T.X 1) ∈ move R.s T.pos := move_intro _ (T.X_mem 1)
  rw [u,t,mem_bot] at a
  exact nonzero T ((MulAut.conj R.s).injective (a.trans (map_one _).symm))

theorem initial : MulAut.conj R.s (T.X 1) = ⁅R.X 1,T.X 1⁆ := by
  have h : ⁅R.X 1,T.X 1⁆ ∈ move R.s T.pos := by
    rw [show move R.s T.pos = ⁅R.pos,T.pos⁆ from (e.swap true).1]
    exact commutator_mem_commutator (R.X_mem 1) (T.X_mem 1)
  obtain ⟨u,b,k⟩ := h
  have m : u ≠ 1 := fun a => e.nontrivial (k.symm.trans ((congrArg (MulAut.conj R.s) a).trans
    (map_one _)))
  rw [only T b m] at k
  exact k

theorem final : MulAut.conj T.s (R.X 1) = ⁅R.X 1,T.X 1⁆ := by
  have b : move (R.s*T.s) R.pos = T.pos := e.shift true
  have h : MulAut.conj (R.s*T.s) (R.X 1) ∈ T.pos := b ▸ move_intro _ (R.X_mem 1)
  have k := only T h ((map_ne_one_iff (MulAut.conj (R.s*T.s)) (MulAut.conj _).injective).mpr
    (nonzero R))
  rw [map_mul,MulAut.mul_apply] at k
  rw [←e.initial,←k,←MulAut.mul_apply,←map_mul,turn_two,map_one]
  rfl

omit [Subsingleton Kˣ] in
theorem commute_left : Commute (R.X 1) ⁅R.X 1,T.X 1⁆ :=
  StringLaw.quiet (e.left true).same (R.X_mem 1)
    (commutator_mem_commutator (R.X_mem 1) (T.X_mem 1))

omit [Subsingleton Kˣ] in
theorem commute_right : Commute (T.X 1) ⁅R.X 1,T.X 1⁆ := by
  have a : ⁅T.pos,⁅T.pos,R.pos⁆⁆ = ⊥ := (e.right true).same
  rw [commutator_comm T.pos R.pos] at a
  exact StringLaw.quiet a (T.X_mem 1) (commutator_mem_commutator (R.X_mem 1) (T.X_mem 1))

end Edge

end QIso.Supplement.MixedPair
