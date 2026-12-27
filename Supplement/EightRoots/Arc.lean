import Supplement.EightRoots.Roots

/-!
# Reading the root sequence from either end

Only commutators with the first group of each order will
be used. The longest representative and its inverse agree by
the braid relation.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F}

namespace Link
variable (P : Link S G)

structure Arc : Prop extends P.Ends where
  period : P.n ^ 8 = 1

structure Intervals : Prop extends P.Arc where
  between : ∀ i j, j < 7 → ⁅P.pos i,P.root i (j+1)⁆ ≤ P.interior i j

theorem inverse_turns : P.n⁻¹ = P.turn false * P.turn true := by
  change (P.turn true * P.turn false)⁻¹ = _
  rw [mul_inv_rev,P.turn_inv,P.turn_inv]

theorem longest : P.word true 8 = P.long := by
  simp only [word,Bool.not_true,Bool.not_false,long,n,turn,pow_succ,pow_zero,
    one_mul,mul_one,mul_assoc]

theorem backwards : P.word false 8 = P.long⁻¹ := by
  rw [long,←inv_pow,P.inverse_turns]
  simp only [word,Bool.not_true,Bool.not_false,pow_succ,pow_zero,one_mul,mul_one,mul_assoc]

end Link

namespace Link.Arc
variable {P : Link S G} (D : P.Arc)
include D

theorem involution : P.long * P.long = 1 := by
  rw [Link.long,←pow_add]
  exact D.period

theorem inverse : P.long⁻¹ = P.long := inv_eq_of_mul_eq_one_left D.involution

theorem complete (i : Bool) : P.word i 8 = P.long := by
  cases i
  · rw [P.backwards,D.inverse]
  exact P.longest

theorem last (i : Bool) : P.root (!i) 7 = P.pos i := by
  apply smul_left_cancel (MulAut.conj (P.turn i))
  change move (P.turn i) (P.root (!i) 7) = P.neg i
  rw [←D.opposite,←D.complete i]
  simp only [Link.root,Link.word,move_mul,move_one,Bool.not_not]

theorem reverse (i : Bool) {j : ℕ} (h : j < 8) :
    P.root i j = P.root (!i) (7-j) := by
  induction j generalizing i with
  | zero => exact (D.last i).symm
  | succ j ih =>
    have e := ih (!i) (by omega)
    rw [Bool.not_not,show 7-j=7-(j+1)+1 by omega] at e
    rw [P.next,e,P.undo]

theorem same (i : Bool) : P.segment i 8 ≤ P.segment (!i) 8 := by
  apply P.segment_le
  intro j h
  rw [D.reverse i h]
  exact P.in_segment (by omega)

theorem positive (i : Bool) : P.segment i 8 = P.U := by
  cases i
  · exact le_antisymm (D.same false) (D.same true)
  rfl

theorem delete (i : Bool) : P.U = P.pos i ⊔ P.rest i := by
  rw [←D.positive i]
  exact P.split i 7

theorem pos_le (i : Bool) : P.pos i ≤ P.U := by rw [D.delete i]; exact le_sup_left

theorem rest_le (i : Bool) : P.rest i ≤ P.U := by rw [D.delete i]; exact le_sup_right

theorem neg_le (i : Bool) : P.neg i ≤ P.V := by
  rw [←D.opposite]
  exact move_le _ (D.pos_le i)

end Link.Arc

end QIso.Supplement.Octagon
