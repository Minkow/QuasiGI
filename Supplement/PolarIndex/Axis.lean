import Supplement.PolarIndex.Plane

/-!
# The regular line

A nonzero vector on a nondegenerate line pairs nontrivially
with itself. A model with identity involution on this line
therefore requires odd characteristic, even with a marking.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarIndex
open Module Polar
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]

theorem regular (O : Model K V) (d : finrank K V = 1) {x : V} (n : x ≠ 0) : O.B x x ≠ 0 := by
  intro b
  apply n
  apply O.B.reg
  intro y
  obtain ⟨a,rfl⟩ := exists_smul_eq_of_finrank_eq_one d n y
  rw [O.B.scale,b,mul_zero]

variable [Finite K] [Finite V]

theorem odd_line (O : Model K V) (d : finrank K V = 1) (f : ∀ c, O.s.σ c = c) :
    (2 : K) ≠ 0 ∧ Odd (Nat.card K) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank K V)
  obtain ⟨x,n⟩ := exists_ne (0 : V)
  have o : (2 : K) ≠ 0 := by
    intro two
    apply regular O d n
    cases m : O.marked with
    | true => rw [O.self m,two,zero_mul]
    | false =>
      have k := O.s.norm
      rw [f] at k
      have r : O.s.η = 1 := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show O.s.η^2 = 1^2 by rw [sq,k,one_pow]) with t|t
        · exact t
        linear_combination t - two
      obtain ⟨a,v⟩ := (O.plain m).2 x
      change O.B x x + a - O.s.η * O.s.σ a = 0 at v
      rwa [r,f,one_mul,add_sub_cancel_right] at v
  refine ⟨o,?_⟩
  letI := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]
  rcases Nat.even_or_odd (Fintype.card K) with ev|h
  · have a := (ev.neg_one_pow (α := K)).symm.trans (FiniteField.pow_card (-1 : K))
    exact False.elim (o (by linear_combination a))
  exact h

end QIso.Supplement.PolarIndex
