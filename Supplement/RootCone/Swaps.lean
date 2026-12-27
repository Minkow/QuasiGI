import Supplement.RootCone.String
import Supplement.MixedPair.Rotation

/-!
# An exact commutator from two opposite strings

The lower half fixes the first group, the upper half
fixes the last one, and the reflection interchanges them.
All nonzero turns have the same effect on the groups,
though their actions on elements may differ.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

variable {F G : Type v} [Field F] [Group G]

structure StringPair (R : Axis F G) (B Z : Subgroup G) : Prop where
  disjoint : B ⊓ Z = ⊥
  separate : ⁅Z,B⁆ = ⊥
  last : ⁅Z,R.pos⁆ = ⊥
  inside : ⁅R.pos,B⁆ ≤ Z
  flip : move R.s B = Z
  back : move R.s Z = B
  stable : ∀ a, move (R.scale a) Z = Z

namespace StringPair
variable {R : Axis F G} {B Z : Subgroup G} (q : StringPair R B Z)
include q

theorem start : ⁅B,R.negRoot⁆ = ⊥ := by
  have b := congrArg (move R.s) q.last
  have k : move R.s R.pos = R.negRoot := R.swapped
  rwa [StringLaw.conjugate,q.back,k,show move R.s ⊥ = ⊥ by rw [move,Subgroup.smul_bot]] at b

theorem downward : ⁅R.negRoot,Z⁆ ≤ B := by
  have b := move_le R.s q.inside
  have k : move R.s R.pos = R.negRoot := R.swapped
  rwa [StringLaw.conjugate,k,q.flip,q.back] at b

theorem turn (a : Fˣ) : move (Pin.turn R a) B = Z := by
  rw [Pin.turn,move_mul,q.flip,q.stable]

theorem value (a : Fˣ) {b : G} (m : b ∈ B) :
    MulAut.conj (Pin.turn R a) b = ⁅R.X a,b⁆ := by
  have t := q.inside (commutator_mem_commutator (R.X_mem a) m)
  have e : MulAut.conj (Pin.turn R a) b ∈ Z :=
    (q.turn a).le (move_intro _ m)
  have y := R.Y_mem (-(↑(a⁻¹) : F))
  rw [Pin.word] at e ⊢
  exact upper_value q.disjoint m t (StringLaw.quiet q.separate t m)
    (one_mul _).symm (StringLaw.quiet q.start m y).symm (by rw [map_one]; exact B.one_mem)
    (q.downward (commutator_mem_commutator y t)) e
    (fun _ w => (StringLaw.quiet q.last w (R.X_mem a)).symm)

theorem at_one {b : G} (m : b ∈ B) : MulAut.conj R.s b = ⁅R.X 1,b⁆ := by
  simpa only [Pin.turn_one,Units.val_one] using q.value 1 m

end StringPair

end QIso.Supplement.TwoLengths
