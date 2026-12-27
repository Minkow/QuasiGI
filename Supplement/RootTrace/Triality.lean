import Supplement.RootTrace.Regular

/-!
# Cubic orientation with no extra degree hypotheses

A cubic extension of a finite field has size at least eight.
The base field may have two elements and the characteristic
may divide the extension degree.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open Multiplicative

variable [Algebra F K] [Finite K] [Finite F] [Finite G]
variable {h : Module.finrank F K = 3} {C : Coroots (Edge.cubic h) G}
namespace Relations
variable (R : Relations C)
include R

omit R [Finite G] [Finite F] in
theorem cube_card (e : Module.finrank F K = 3) : Nat.card K = Nat.card F ^ 3 := by
  rw [←e]
  exact Module.natCard_eq_pow_finrank

theorem cubic_model : RootModel G := by
  have t := cube_card h
  have s : 2 < Nat.card K := by
    rw [t]
    exact lt_of_lt_of_le (by decide : 2 < 2^3)
      (Nat.pow_le_pow_left (Finite.one_lt_card_iff_nontrivial.mpr inferInstance) 3)
  exact R.model s ((Apartment.triality C R s).triality_data t)

end Relations

end QIso.Supplement.Hexagon
