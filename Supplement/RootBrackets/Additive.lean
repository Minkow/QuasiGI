import Supplement.RootBrackets.Turns
import Supplement.RootBrackets.Product

/-!
# An obstruction from the long-root commutator

A nontrivial bracket of B and Z intertwines the norm on the
short field with an injective linear parameter. Finiteness
then forces the norm to be an additive bijection.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open Multiplicative

theorem onto_scalars [Algebra F K] [Finite K] {n : K → F} (i : Function.Injective n) :
    Function.Surjective n := by
  have j := (algebraMap F K).injective
  intro y
  obtain ⟨x,h⟩ := Finite.surjective_of_injective (j.comp i) (algebraMap F K y)
  exact ⟨x,j h⟩

namespace Coordinates
variable (P : Coordinates K F G)

def AdditiveNorm := ∀ x y, P.N (x+y) = P.N x + P.N y

theorem injective_N (h : P.AdditiveNorm) : Function.Injective P.N := by
  intro x y e
  by_contra n
  apply P.N_ne (sub_ne_zero.mpr n)
  apply add_right_cancel (b := P.N y)
  rw [←h,sub_add_cancel,e,zero_add]

end Coordinates

variable [Algebra F K] {L : Edge F K} {C : Coroots L G}
variable {P : Coordinates K F G} {i : Bool}
namespace Apartment
variable (S : Apartment P)
include S
variable [Finite G]
variable [Finite F] [Finite K]

omit [Finite F] in
theorem additive_of_bz (h : ¬ ∀ x y, Commute (P.B x) (P.Z y)) : P.AdditiveNorm := by
  push Not at h
  obtain ⟨b,z,t⟩ := h
  obtain ⟨c,hc⟩ := S.bz_coeff b z
  have n : c ≠ 0 := fun f => t (commutatorElement_eq_one_iff_commute.mp (by rw [hc,f,P.init_C]))
  let g := fun y => ⁅P.B b,P.Z (y*z)⁆
  have a : ∀ x y, g (x+y) = g x * g y := by
    intro x y
    unfold g
    rw [add_mul,P.Z_plus]
    apply bracket_sum_right
    obtain ⟨w,l⟩ := S.bz_coeff b (y*z)
    rw [l]
    exact (S.CZ _ _).symm
  have m : ∀ x, g (P.N x) = P.C (x*c) := by
    intro x
    by_cases u : x = 0
    · simp [g,u,commutatorElement_def]
    let y := Units.mk0 x u
    obtain ⟨j,w⟩ := S.action y 1
    have r := congrArg (MulAut.conj j) hc
    rw [map_commutatorElement,w.b,w.z,w.c,one_pow,mul_one,map_one,mul_one,Units.val_one,one_mul] at r
    change g (P.N y) = _
    rw [P.N_unit]
    exact r
  have l : Function.Injective (g ∘ P.N) := by
    intro x y e
    simp only [Function.comp_apply,m,P.C_injective.eq_iff,mul_left_inj' n] at e
    exact e
  have j : Function.Injective g := by
    have s := onto_scalars (F := F) (K := K) (Function.Injective.of_comp l)
    intro x y
    obtain ⟨r,rfl⟩ := s x
    obtain ⟨v,rfl⟩ := s y
    exact fun e => congrArg P.N (l (a₁ := r) (a₂ := v) e)
  intro x y
  apply j
  rw [a,m,m,m,add_mul,P.C_plus]

end Apartment

end QIso.Supplement.Hexagon
