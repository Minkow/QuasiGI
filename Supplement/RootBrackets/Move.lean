import Supplement.RootBrackets.Ratio
import Supplement.RootBrackets.Turns

/-!
# Propagation from a nonzero D-coordinate

A torus element sending one nonzero parameter to another
normalizes both testing groups B and C.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open Multiplicative

theorem rescale_preimage {E : Type v} [Field E] (a : Eˣ) (x : E) :
    ∃ y, (a : E)*y = x := ⟨↑a⁻¹*x,by rw [←mul_assoc,←Units.val_mul,mul_inv_cancel,Units.val_one,one_mul]⟩

variable [Algebra F K] {L : Edge F K} {C : Coroots L G}
variable {P : Coordinates K F G} {i : Bool}
namespace Apartment
variable (S : Apartment P)
include S
variable [Finite K]

theorem change_D {d z : K} (n : d ≠ 0) (m : z ≠ 0) :
    ∃ a, MulAut.conj (P.t a 1) (P.D d) = P.D z := by
  obtain ⟨a,u⟩ := S.ratio_onto (Units.mk0 (z/d) (div_ne_zero m n))
  refine ⟨a,?_⟩
  rw [P.paired_D,u,Units.val_mk0,div_mul_cancel₀ _ n]

theorem all_B {d : K} (n : d ≠ 0) (h : ∀ x, Commute (P.B x) (P.D d)) :
    ∀ x y, Commute (P.B x) (P.D y) := by
  intro x y
  by_cases m : y = 0
  · rw [m,P.init_D]
    exact Commute.one_right _
  obtain ⟨a,r⟩ := S.change_D n m
  obtain ⟨w,e⟩ := rescale_preimage ((1:Fˣ)^2/P.down a) x
  have q := (h w).map (MulAut.conj (P.t a 1))
  rw [r,Coordinates.B,P.long_weight,e] at q
  exact q

theorem all_C {d : K} (n : d ≠ 0) (h : ∀ x, Commute (P.C x) (P.D d)) :
    ∀ x y, Commute (P.C x) (P.D y) := by
  intro x y
  by_cases m : y = 0
  · rw [m,P.init_D]
    exact Commute.one_right _
  obtain ⟨a,r⟩ := S.change_D n m
  obtain ⟨w,e⟩ := rescale_preimage (P.ratio a)⁻¹ x
  have q := (h w).map (MulAut.conj (P.t a 1))
  rw [r,P.paired_C,e] at q
  exact q

theorem cd_of_ez [Finite G] (ce : ∀ x y, Commute (P.C x) (P.E y))
    (r : ¬ ∀ x y, Commute (P.E x) (P.Z y)) : ∀ x y, Commute (P.C x) (P.D y) := by
  push Not at r
  obtain ⟨x,y,t⟩ := r
  obtain ⟨d,v⟩ := S.ez_coeff x y
  have n : d ≠ 0 := fun e => t (commutatorElement_eq_one_iff_commute.mp (by rw [v,e,P.init_D]))
  exact S.all_C n fun z => by rw [←v]; exact central_bracket (ce z x) (S.CZ z y)

end Apartment

end QIso.Supplement.Hexagon
