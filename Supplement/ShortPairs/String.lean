import Supplement.RootCone.Swaps
import Supplement.Bruhat.Positive

/-!
# A rank-one string with an intermediate group

Reading off the last coordinate uses only the group
interchanges and commutator inclusions. No parameter or
surjectivity condition is imposed on the middle group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

variable {K G : Type v} [Field K] [Group G]

structure DoubleString (R : Axis K G) (B M Z : Subgroup G) : Prop where
  disjoint : (B ⊔ M) ⊓ Z = ⊥
  fixed : ⁅Z,B⁆ = ⊥
  middle : ⁅Z,M⁆ = ⊥
  last : ⁅Z,R.pos⁆ = ⊥
  range : ⁅R.pos,B⁆ ≤ M ⊔ Z
  next : ⁅R.pos,M⁆ ≤ Z
  flip : move R.s B = Z
  back : move R.s Z = B
  side : move R.s M = M

namespace DoubleString
variable {R : Axis K G} {B M Z : Subgroup G} (q : DoubleString R B M Z)
include q

theorem start : ⁅B,R.negRoot⁆ = ⊥ := by
  have k := congrArg (move R.s) q.last
  have r : move R.s R.pos = R.negRoot := R.swapped
  rwa [StringLaw.conjugate,q.back,r,show move R.s ⊥ = ⊥ by rw [move,Subgroup.smul_bot]] at k

theorem lower : ⁅R.negRoot,M⁆ ≤ B := by
  have k := move_le R.s q.next
  have r : move R.s R.pos = R.negRoot := R.swapped
  rwa [StringLaw.conjugate,q.side,r,q.back] at k

theorem downward : ⁅R.negRoot,Z⁆ ≤ B ⊔ M := by
  have k := move_le R.s q.range
  have r : move R.s R.pos = R.negRoot := R.swapped
  have e : move R.s (M ⊔ Z) = move R.s M ⊔ move R.s Z :=
    Subgroup.map_sup M Z (MulAut.conj R.s).toMonoidHom
  rwa [StringLaw.conjugate,r,q.flip,e,q.side,q.back,sup_comm M B] at k

theorem remainder (a : Kˣ) {b : G} (m : b ∈ B)
    (s : MulAut.conj (Pin.turn R a) b ∈ Z) :
    ⁅R.X a,b⁆ * (MulAut.conj (Pin.turn R a) b)⁻¹ ∈ M := by
  have t := q.range (commutator_mem_commutator (R.X_mem a) m)
  have n : M ≤ Z.normalizer :=
    StringLaw.normalizes (((commutator_comm _ _).trans q.middle).le.trans bot_le)
  obtain ⟨v,o,z,l,e⟩ := sup_factors n t
  have y := R.Y_mem (-(↑(a⁻¹) : K))
  have j := q.lower (commutator_mem_commutator y o)
  have f : MulAut.conj (R.Y (-(↑(a⁻¹) : K))) v ∈ B ⊔ M := by
    rw [Pin.subtract]
    exact mul_mem (mem_sup_left j) (mem_sup_right o)
  rw [Pin.word] at s ⊢
  have r := upper_value q.disjoint (mem_sup_left m) l (StringLaw.quiet q.fixed l m) e.symm
    (StringLaw.quiet q.start m y).symm f (q.downward (commutator_mem_commutator y l)) s
    (fun _ w => (StringLaw.quiet q.last w (R.X_mem a)).symm)
  rw [r,←e,mul_inv_cancel_right]
  exact o

end DoubleString

end QIso.Supplement.TwoLengths
