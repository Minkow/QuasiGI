import Supplement.FiveDegree.Axis
import Supplement.SmallDegree.Narrow

/-!
# Odd-dimensional isometry counts

The last line forces odd characteristic when the involution is
trivial. Peeling twice in dimension five gives a bound of twice
the tenth power of the field size in this case.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FiveDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}
open FullDegree Hyperbolic Index SmallDegree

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

omit [Finite K] [Finite V] in
theorem one_null (O : Model K V) (d : finrank K V = 1) :
    Nat.card (Shell O 0) = 1 := by
  have r (x : Shell O 0) : x.val = 0 := by
    by_contra n
    exact regular O d n (x.property.1.trans (O.B.zero_right _))
  letI : Subsingleton (Shell O 0) := ⟨fun x y => Subtype.ext ((r x).trans (r y).symm)⟩
  letI : Nonempty (Shell O 0) := ⟨⟨0,rfl,rfl⟩⟩
  exact Nat.card_unique

theorem thin_three (O : Model K V) (d : finrank K V = 3) (f : ∀ c, O.s.σ c = c)
    (w : width O = 1) :
    Nat.card (Shell O 0) = Nat.card K ^ 2 ∧
      Nat.card (fullGroup O) ≤ 2 * Nat.card K ^ 3 := by
  obtain ⟨P⟩ := PolarIndex.pair O (by omega)
  have t : finrank K P.part.rest = 1 := by have := P.rank; omega
  have g : 2 ≤ Nat.card K := Finite.one_lt_card
  have a : Nat.card (Shell O 0) = Nat.card K ^ 2 := by
    rw [singular_count P,one_null _ t,d,w,mul_one,mul_one,
      show 3-2 = 1 by decide,pow_one,←add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ Nat.card K),sq]
  refine ⟨a,(peel_level P w).trans ?_⟩
  rw [a,d,show 3-2 = 1 by decide,pow_one]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (axis_order P.residual t f))).trans ?_
  exact le_of_eq (by ring)

theorem thin_five (O : Model K V) (d : finrank K V = 5) (f : ∀ c, O.s.σ c = c)
    (w : width O = 1) :
    Nat.card (fullGroup O) ≤ 2 * Nat.card K ^ 10 := by
  obtain ⟨P⟩ := PolarIndex.pair O (by omega)
  have t : finrank K P.part.rest = 3 := by have := P.rank; omega
  obtain ⟨e,b⟩ := thin_three P.residual t f w
  have g : 2 ≤ Nat.card K := Finite.one_lt_card
  have a : Nat.card (Shell O 0) = Nat.card K ^ 4 := by
    rw [singular_count P,e,d,w,mul_one,show 5-2 = 3 by decide,
      show Nat.card K * Nat.card K^2 = Nat.card K^3 by ring,←add_one_mul,
      Nat.sub_add_cancel (by omega : 1 ≤ Nat.card K)]
    ring
  apply (peel_level P w).trans
  rw [a,d,show 5-2 = 3 by decide]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b)).trans ?_
  exact le_of_eq (by ring)

end QIso.Supplement.FiveDegree
