import Supplement.OvoidPanel.Ends
import Supplement.Gallery.Words

/-!
# Normalization and separation by diagonal elements

The first torus character is onto even with the second
character held at one. Thus the one-parameter endpoint cannot
lie in the two-parameter endpoint.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Ovoid Suzuki
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Twist F}

namespace Link
variable (P : Link S G)

theorem lex {i j : Bool} [Finite F] (h : Nat.card (P.pos i) = Nat.card (P.pos j)) :
    i = j := by
  have t : Nat.card F < Nat.card F^2 := by
    have d : 1 < Nat.card F := Finite.one_lt_card
    rw [sq]
    exact lt_mul_self d
  rw [P.pos_size,P.pos_size] at h
  cases i <;> cases j <;> simp_all only [Bool.false_eq_true, ↓reduceIte,
    ne_of_lt t,ne_of_gt t]

theorem pos_le [Finite F] [Finite G] {i j : Bool} (h : P.pos i ≤ P.pos j) : i = j := by
  cases i <;> cases j
  · rfl
  · have e := Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective h)
    rw [P.pos_size,P.pos_size] at e
    exact (not_lt.mpr e (by
      change Nat.card F < Nat.card F ^ 2
      rw [sq]
      exact lt_mul_self (show 1 < Nat.card F from Finite.one_lt_card))).elim
  · obtain ⟨a,b⟩ := Suzuki.unit_ne S
    have m : P.A.X 1 ∈ P.B.pos := h (P.A.X_mem 1)
    have y : P.A.X 1 ∈ P.B.j.range := by
      rw [←P.B.span]
      exact mem_sup_left m
    have r := (P.acts a).pos 1
    rw [mul_one,MulAut.conj_apply,(P.stays a y).mul_inv_cancel] at r
    exact (b (Units.ext (P.A.inj r.symm))).elim
  rfl

variable [Finite F] [Finite G]

theorem turn_normal (i : Bool) : P.turn i ∈ P.t.range.normalizer := by
  apply mem_normalizer_fintype
  rintro _ ⟨⟨a,b⟩,rfl⟩
  have y : P.t (a,b) ∈ P.t.range := ⟨_,rfl⟩
  cases i
  · rw [←MulAut.conj_apply,turn,(P.wtB a b).through]
    exact mul_mem (mul_mem (P.second_mem _) (inv_mem (P.second_mem _))) y
  rw [←MulAut.conj_apply,turn,(P.wtA a b).through]
  exact mul_mem (P.first_mem _) y

omit [Finite F] in
theorem torus_pos (i : Bool) : P.t.range ≤ (P.pos i).normalizer := by
  rintro _ ⟨⟨a,b⟩,rfl⟩
  apply mem_normalizer_fintype
  cases i
  · intro x m
    obtain ⟨p,rfl⟩ := P.B.member m
    rw [←MulAut.conj_apply,(P.wtB a b).pos]
    exact P.B.mem _
  rintro _ ⟨x,rfl⟩
  rw [←MulAut.conj_apply,(P.wtA a b).pos]
  exact P.A.X_mem _

end Link

end QIso.Supplement.Octagon
