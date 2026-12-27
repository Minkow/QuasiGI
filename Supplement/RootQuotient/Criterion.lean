import Supplement.RootQuotient.Leading
import Supplement.RootQuotient.Stable

/-!
# Additivity in the doubly degenerate case

Reduce the commutator product formula modulo D, Z and C.
The coefficient on E is an additive function and is a fixed
nonzero multiple of the norm.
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
namespace Orientation
variable (o : Orientation P C i) (R : Relations C) [Finite G]
include o R
open Apartment
variable [Finite F] [Finite K] (S : Apartment P)
include S

omit o R [Finite F] [Finite K] [Finite G] S in
theorem move_across (a b g h : G) :
    (a*g)*(b*h) = (a * MulAut.conj g b) * (g*h) := by
  rw [MulAut.conj_apply]
  group

theorem criterion (ad : ∀ x y, Commute (P.A x) (P.D y))
    (ez : ∀ x y, Commute (P.E x) (P.Z y)) : P.AdditiveNorm := by
  obtain ⟨e,n,h⟩ := o.leading R S
  intro x y
  obtain ⟨a,u,f⟩ := h x
  obtain ⟨b,v,g⟩ := h y
  obtain ⟨c,k,w⟩ := h (x+y)
  have t : P.A (x+y) = P.A y * P.A x := by rw [add_comm]; exact P.short.plus _ _
  have j : MulAut.conj (P.A y) (P.E (P.N x * e)) = P.E (P.N x * e) :=
    (S.EA _ _).symm.mul_inv_cancel
  rw [t,bracket_left,f,g,map_mul,j,move_across,←P.E_plus] at w
  have l := o.preserve_A R S ad y u
  have d := o.preserve_E R S ez (P.N x * e) v
  have r := o.unique_E R ((C.segment (!i) 2 5).mul_mem l d) k w
  exact mul_right_cancel₀ n (by rw [add_mul]; exact r.symm)

end Orientation

namespace Apartment
variable (S : Apartment P)
include S
variable [Finite G]
variable [Finite F] [Finite K]

theorem additive_of_cd (h : ∀ x y, Commute (P.C x) (P.D y)) : P.AdditiveNorm := by
  by_cases m : ∀ x y, Commute (P.B x) (P.Z y)
  · obtain ⟨_,_,_,R,o⟩ := S.placed
    exact o.criterion R S (S.cd_iff_ad.mp h) (S.bz_iff_ez.mp m)
  exact S.additive_of_bz m

theorem nonzero_cd (h : Nat.card F < Nat.card K) :
    ¬ ∀ x y, Commute (P.C x) (P.D y) :=
  fun t => h.not_ge (Nat.card_le_card_of_injective _ (P.injective_N (S.additive_of_cd t)))

end Apartment

end QIso.Supplement.Hexagon
