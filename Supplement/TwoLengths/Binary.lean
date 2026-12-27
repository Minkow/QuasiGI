import Supplement.TwoLengths.Turns

/-!
# The short ordinary edge over the binary field

A nontrivial subgroup of a binary root group is the entire
group. The two signed identities then follow by transporting
the opposite-sign commutation relations.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node
variable {F K G : Type v} [Field F] [Field K] [Group G]
open Pin

theorem cross (P : Frame F K G) {i j : Node} (n : i ≠ j) (b : Bool) :
    ⁅side (P.axis i) (!b),side (P.axis j) b⁆ = ⊥ := by
  rw [eq_bot_iff,commutator_le]
  cases b
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact mem_bot.mpr (commutatorElement_eq_one_iff_commute.mpr (P.cross i j n x y))
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  exact mem_bot.mpr (commutatorElement_eq_one_iff_commute.mpr (P.cross j i n.symm y x).symm)

theorem fills [Subsingleton Kˣ] (R : Axis K G) {M : Subgroup G} {g : G}
    (m : M ≠ ⊥) (h : M ≤ move g R.pos) : M = move g R.pos := by
  letI := M.nontrivial_iff_ne_bot.mpr m
  obtain ⟨x,n⟩ := exists_ne (1 : M)
  obtain ⟨y,k,e⟩ := h x.property
  have a : y ≠ 1 := by
    intro p
    apply n
    apply Subtype.ext
    rw [←e,p,map_one]
    rfl
  have l : MulAut.conj g (R.X 1) ∈ M := by
    rw [←MixedPair.Binary.only R k a]
    exact e.symm ▸ x.property
  refine le_antisymm h ?_
  rintro _ ⟨z,t,rfl⟩
  by_cases b : z = 1
  · rw [b,map_one]
    exact M.one_mem
  rw [MixedPair.Binary.only R t b]
  exact l

theorem fixed_of_commutation (R T : Axis K G) (a : ⁅R.pos,T.pos⁆ = ⊥)
    (b : ⁅R.negRoot,T.pos⁆ = ⊥) : move R.s T.pos = T.pos := by
  rw [←Pin.turn_one]
  exact Pin.turn_normalizes R 1 true (StringLaw.normalizes (a.le.trans bot_le))
    (StringLaw.normalizes (b.le.trans bot_le))

theorem test [Subsingleton Kˣ] (R T : Axis K G) (b : Bool)
    (u : ⁅side R (!b),side T b⁆ = ⊥)
    (k : ⁅side R b,side T b⁆ = move R.s (side T b)) :
    A2.Test (side R b) (side R (!b)) (side T b) := by
  refine ⟨u,?_,?_⟩
  · have a := congrArg (move R.s) u
    rw [StringLaw.conjugate,reflection_side,Bool.not_not,
      show move R.s ⊥ = ⊥ by rw [move,Subgroup.smul_bot]] at a
    rw [k]
    exact a
  have a := congrArg (move R.s) k
  rw [StringLaw.conjugate,reflection_side,←move_mul,MixedPair.Binary.turn_two,move_one] at a
  rw [k]
  exact a

end QIso.Supplement.TwoLengths
