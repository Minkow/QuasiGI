import Supplement.RootTrace.Pairing

/-!
# Nondegenerate trace duality

The trace of one can vanish. Instead use the full trace
pairing, nondegenerate for finite fields in every characteristic.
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

theorem as_trace : ∃ c : K, ∀ x y : K, ⁅P.C x,P.D y⁆ = P.Z (Algebra.trace F K (c*(x*y))) := by
  obtain ⟨c,h⟩ := ((Algebra.traceForm F K).toDual (traceForm_nondegenerate F K)).surjective S.pairing
  refine ⟨c,?_⟩
  intro x y
  rw [S.product,←h,LinearMap.BilinForm.toDual_def,Algebra.traceForm_apply]

theorem realize_trace (n : ¬ ∀ x y, Commute (P.C x) (P.D y)) (u : K) :
    ∃ w : K, ∀ x : K, ⁅P.C w,P.D x⁆ = P.Z (Algebra.trace F K (u*x)) := by
  obtain ⟨c,h⟩ := S.as_trace
  have m : c ≠ 0 := by
    intro t
    apply n
    intro x y
    exact commutatorElement_eq_one_iff_commute.mp (by rw [h,t,zero_mul,map_zero,P.init_Z])
  exact ⟨u/c,fun x => by rw [h,←mul_assoc,mul_div_cancel₀ _ m]⟩

end Apartment

end QIso.Supplement.Hexagon
