import Supplement.RootBrackets.Shear
import Supplement.RootBrackets.Move

/-!
# Centralization of the two intermediate coordinates

If B commutes with Z, conjugation by B adds a Z-factor to
E. This factor disappears from the bracket of C with E.
A nonzero D-coordinate would force B and D to commute.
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

theorem move_E (h : ∀ x y, Commute (P.B x) (P.Z y)) (x y : F) :
    MulAut.conj (P.B x) (P.E y) = P.E y * P.Z (x*y) := by
  rw [(S.bz_iff_ez.mp h _ _).eq,←S.BE h,commutatorElement_def,inv_mul_cancel_right]
  rfl

theorem fix_ce (h : ∀ x y, Commute (P.B x) (P.Z y)) (b : F) (c : K) (e : F) :
    MulAut.conj (P.B b) ⁅P.C c,P.E e⁆ = ⁅P.C c,P.E e⁆ := by
  rw [map_commutatorElement,S.move_E h,
    show MulAut.conj (P.B b) (P.C c) = P.C c from (S.BC b c).mul_inv_cancel,
    bracket_right,commutatorElement_eq_one_iff_commute.mpr (S.CZ _ _),map_one,mul_one]

theorem highest (h : ∀ x y, Commute (P.B x) (P.Z y))
    (n : ¬ ∀ x y, Commute (P.C x) (P.E y)) (c : K) (e : F) :
    ∃ z, ⁅P.C c,P.E e⁆ = P.Z z := by
  obtain ⟨d,z,r⟩ := S.ce_coeff c e
  by_cases m : d = 0
  · exact ⟨z,by rw [r,m,P.init_D,one_mul]⟩
  exfalso
  apply n
  apply S.ce_iff_bd.mpr
  apply S.all_B m
  intro b
  have k := S.fix_ce h b c e
  rw [r,map_mul,show MulAut.conj (P.B b) (P.Z z) = P.Z z from (h b z).mul_inv_cancel] at k
  have v := mul_right_cancel k
  show P.B b * P.D d = P.D d * P.B b
  rw [←mul_inv_eq_iff_eq_mul]
  exact v

end Apartment

end QIso.Supplement.Hexagon
