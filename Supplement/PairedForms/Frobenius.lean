import Supplement.PairedForms.Expand
import Mathlib.FieldTheory.Finite.Basic

/-!
# The quadratic Frobenius

The order of the relative Frobenius is the extension degree.
Thus the field involution and a moved element are obtained
without a fixed characteristic or a presentation of the field.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PairedForms
open Multiplicative Fusion
universe v u w t
variable {G F : Type v} [Group G] [Field F] {I : Type u} {J : Type w}
  {L : Multiplicative F →* G}

namespace Involution
variable {K : Type v} [Field K] [Algebra F K] [Finite F] [Finite K]

def quadratic (d : Module.finrank F K = 2) : Involution F K := by
  letI := Fintype.ofFinite F
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F K
  have o : orderOf σ = 2 :=
    (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic F K).trans d
  refine ⟨algebraMap F K,σ.toRingEquiv,?_,fun x => σ.commutes x,?_⟩
  · intro x
    have h := pow_orderOf_eq_one σ
    rw [o,sq] at h
    change (σ*σ) x = x
    rw [h]
    rfl
  by_contra! h
  have e : σ = 1 := AlgEquiv.ext h
  rw [e,orderOf_one] at o
  contradiction

theorem formula (d : Module.finrank F K = 2) (x y : K) :
    (quadratic d).form x y = x*y^Nat.card F + x^Nat.card F*y := by
  letI := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  rfl

end Involution

end QIso.Supplement.PairedForms
