import Supplement.RootSimple.Even
import Supplement.RootSimple.Odd
import Supplement.RootOrder.Equivalent

/-!
# Simplicity in the split and cubic presentations

No isomorphism with a named group is needed. We apply the
quotient argument directly to the given ambient group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open MulAction

variable [Algebra F K] {L : Edge F K} {C : Coroots L G}
variable {H : Type v} [Group H]
variable {P : Coordinates K F G} {π : G →* H}
namespace Apartment
variable (S : Apartment P)
include S

theorem nonabelian [Finite K] : Diagonal.Nonabelian G := by
  have s := S.large
  letI : Nontrivial Kˣ := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_units]; omega)
  obtain ⟨a,n⟩ := exists_ne (1 : Kˣ)
  obtain ⟨g,w⟩ := S.action a 1
  refine ⟨g,P.A 1,?_⟩
  intro h
  have m := w.a 1
  rw [mul_one,MulAut.conj_apply,h,mul_inv_cancel_right] at m
  exact n (Units.ext (P.short.inj m.symm))

theorem simple [Finite G] [Finite K] [Finite F] : IsSimpleGroup G := by
  letI : Nontrivial G := ⟨P.A 1,1,fun e => one_ne_zero (P.short.inj (e.trans P.short.zero.symm))⟩
  constructor
  intro N h
  by_cases b : N = ⊥
  · exact Or.inl b
  right
  let ρ := QuotientGroup.mk' N
  have e : ρ.ker = N := QuotientGroup.ker_mk' N
  have v : ρ.ker ≠ ⊥ := by rwa [e]
  rw [←e]
  by_cases u : CharP F 2
  · exact S.even_kernel v
  exact S.odd_kernel u v

end Apartment

namespace Gallery
variable [Finite G] [Finite K] [Finite F]

theorem split_simple {C : Coroots (Edge.split F) G} (D : Gallery C) (s : 2 < Nat.card F) :
    IsSimpleGroup G ∧ Diagonal.Nonabelian G := by
  have a := Apartment.split C D.order_input.relations s
  exact ⟨a.simple,a.nonabelian⟩

theorem cubic_simple {h : Module.finrank F K = 3} {C : Coroots (Edge.cubic h) G}
    (D : Gallery C) : IsSimpleGroup G ∧ Diagonal.Nonabelian G := by
  have t := Relations.cube_card h
  have s : 2 < Nat.card K := by
    rw [t]
    exact lt_of_lt_of_le (by decide : 2 < 2^3)
      (Nat.pow_le_pow_left (Finite.one_lt_card_iff_nontrivial.mpr inferInstance) 3)
  have a := Apartment.triality C D.order_input.relations s
  exact ⟨a.simple,a.nonabelian⟩

end Gallery

end QIso.Supplement.Hexagon
