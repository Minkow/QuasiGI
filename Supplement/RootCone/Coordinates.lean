import Supplement.RootCone.Line

/-!
# A pair with a prescribed product coordinate

Take the other vector at parameter s by pulling the central
element at s back through the reflection. The turn formula
now gives the parameter product for every t.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

variable {F G : Type v} [Field F] [Group G]
open Multiplicative

namespace StringPair
variable {R : Axis F G} {B Z : Subgroup G} (q : StringPair R B Z) {b : G} (m : b ∈ B)

def partner (q : StringPair R B Z) {b : G} (m : b ∈ B) (s : F) :=
  MulAut.conj R.s⁻¹ (q.line m (ofAdd s))

include q m

theorem partner_mem (s : F) : q.partner m s ∈ B := by
  have a : move R.s⁻¹ Z = B := by rw [←q.flip,move_inv]
  exact a.le (move_intro _ (q.member m s))

theorem product (t s : F) :
    ⁅R.X t,q.partner m s⁆ = q.line m (ofAdd (t*s)) := by
  by_cases n : t = 0
  · rw [n,R.zero,commutatorElement_one_left,zero_mul,show ofAdd (0:F) = 1 from rfl,map_one]
  let a := Units.mk0 t n
  calc
    _ = MulAut.conj (Pin.turn R a) (q.partner m s) := (q.value a (q.partner_mem m s)).symm
    _ = MulAut.conj (R.scale a) (q.line m (ofAdd s)) := by
      rw [partner,Pin.turn,←MulAut.mul_apply,←map_mul,mul_inv_cancel_right]
    _ = _ := q.scale m a s

theorem full [Finite F] [Finite G] (n : b ≠ 1) (d : Nat.card Z = Nat.card F) :
    (q.line m).range = Z := by
  apply eq_of_le_of_card_ge
  · rintro _ ⟨x,rfl⟩
    exact q.member m x.toAdd
  rw [d]
  exact (Nat.card_congr (ofAdd.trans (Equiv.ofInjective _ (q.transitive m n).injective))).le

end StringPair

end QIso.Supplement.TwoLengths
