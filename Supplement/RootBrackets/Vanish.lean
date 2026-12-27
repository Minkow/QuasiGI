import Supplement.RootBrackets.Odd
import Supplement.RootBrackets.Fixed

/-!
# Centrality of C with E, including characteristic two

In characteristic two any nonzero remaining bracket of C and
E would intertwine the additive squaring map with N. This
would force characteristic three. The argument needs more
than two elements only in the short field.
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

theorem additive_of_ce [CharP F 2] (n : ¬ ∀ x y, Commute (P.C x) (P.E y)) : P.AdditiveNorm := by
  have b := S.bz_of_two
  have q := S.highest b n
  push Not at n
  obtain ⟨c,e,r⟩ := n
  obtain ⟨z,v⟩ := q c e
  have l : z ≠ 0 := fun m => r (commutatorElement_eq_one_iff_commute.mp (by rw [v,m,P.init_Z]))
  let g := fun x => ⁅P.C (x*c),P.E e⁆
  have u : ∀ x y, g (x+y) = g x * g y := by
    intro x y
    unfold g
    rw [add_comm,add_mul,P.C_plus]
    apply bracket_sum_left
    obtain ⟨w,h⟩ := q (x*c) e
    rw [h]
    exact S.CZ _ _
  have a : ∀ x : K, g (x^2) = P.Z (P.N x*z) := by
    intro x
    by_cases m : x = 0
    · simp [m,g,commutatorElement_def]
    let t := Units.mk0 x m
    have w := congrArg (MulAut.conj (P.t t (P.down t))) v
    rw [map_commutatorElement,P.C_weight,P.E_weight,P.Z_weight,div_self',map_one,div_one,
      Units.val_one,one_mul,Units.val_pow_eq_pow_val,←P.N_unit] at w
    exact w
  have h : (↑(2 : ℕ) : F) = 0 := CharP.cast_eq_zero F 2
  letI : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
    (by simpa only [map_natCast,map_zero] using congrArg (algebraMap F K) h)
  intro x y
  apply mul_right_cancel₀ l
  apply P.Z_injective
  rw [←a,add_pow_char,u,a,a,add_mul,P.Z_plus]

theorem CE (x : K) (y : F) : Commute (P.C x) (P.E y) := by
  by_cases k : CharP F 2
  · by_contra h
    have t := S.char_three (S.additive_of_ce (fun s => h (s x y)))
    exact (by decide : 2 ≠ (3 : ℕ)) (CharP.eq F k t)
  exact S.ce_odd k x y

theorem BD (x : F) (y : K) : Commute (P.B x) (P.D y) := S.ce_iff_bd.mp S.CE x y

theorem AZ (x : K) (y : F) : Commute (P.A x) (P.Z y) := S.az_of_ce S.CE x y

theorem bz_of_cd (h : ¬ ∀ x y, Commute (P.C x) (P.D y)) :
    ∀ x y, Commute (P.B x) (P.Z y) := by
  apply S.bz_iff_ez.mpr
  by_contra t
  exact h (S.cd_of_ez S.CE t)

end Apartment

end QIso.Supplement.Hexagon
