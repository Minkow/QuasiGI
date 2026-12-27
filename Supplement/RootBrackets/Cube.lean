import Supplement.RootBrackets.Additive

/-!
# The exceptional characteristic

An additive norm is injective. Restricting to the base field
then gives additive cubing on a field of size greater than two,
forcing characteristic three.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open Multiplicative

variable [Algebra F K] {L : Edge F K} {C : Coroots L G}
variable {P : Coordinates K F G} {i : Bool}
namespace Apartment
variable (S : Apartment P)
include S
variable [Finite G]
variable [Finite F] [Finite K]

omit S [Finite G] [Finite F] [Finite K] in
theorem base_cube (inc : ∀ a : Fˣ, (P.lift a : K) = algebraMap F K a) (x : F) :
    P.N (algebraMap F K x) = x^3 := by
  by_cases h : x = 0
  · simp [h]
  let a := Units.mk0 x h
  change P.N (algebraMap F K a) = (a : F)^3
  rw [←inc,P.N_unit,P.cube,Units.val_pow_eq_pow_val]

omit [Finite G] [Finite K] in
theorem char_three (h : P.AdditiveNorm) : CharP F 3 := by
  have s := S.large.trans_le (Nat.card_le_card_of_injective _ (P.injective_N h))
  letI : Nontrivial Fˣ := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_units]; omega)
  obtain ⟨x,n⟩ := exists_ne (-1 : Fˣ)
  have u : (x : F)+1 ≠ 0 := fun m => n (Units.ext (add_eq_zero_iff_eq_neg.mp m))
  have m := h (algebraMap F K ↑x) (algebraMap F K 1)
  rw [←map_add,base_cube S.included,base_cube S.included,base_cube S.included,one_pow] at m
  have t : (3 : F) * (x : F) * (↑x+1) = 0 := by
    calc
      _ = ((x : F)+1)^3 - ((x : F)^3+1) := by ring
      _ = 0 := sub_eq_zero.mpr m
  have r := (mul_eq_zero.mp ((mul_eq_zero.mp t).resolve_right u)).resolve_right x.ne_zero
  exact (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr (by simpa using r)

theorem bz_of_two [CharP F 2] : ∀ x y, Commute (P.B x) (P.Z y) := by
  by_contra h
  have := CharP.eq F (inferInstance : CharP F 2) (S.char_three (S.additive_of_bz h))
  contradiction

end Apartment

end QIso.Supplement.Hexagon
