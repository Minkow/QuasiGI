import Supplement.Gallery.Order
import Supplement.Threshold.Tests

/-!
# An intrinsic bound for the rank-two presentations

The first torus coordinate supplies an element of order k-1.
The two-generator result then bounds the automorphism group
without using a theorem on its structure.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup MulAction
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
variable [Algebra F K] {L : Edge F K} {C : Coroots L G}

namespace Gallery
variable (D : Gallery C) [Finite G]

variable [Finite K] [Finite F]

omit [Finite G] [Finite F] [Finite K] in
theorem compare {k h : ℕ} (a : k ≤ 2*h) (b : 2^40 ≤ h) : k^14 ≤ h^20 := by
  have u : 2^14 ≤ h^6 := le_trans (by decide : 2^14 ≤ 2^40)
    (b.trans (Nat.le_self_pow (by decide) _))
  exact (Nat.pow_le_pow_left a 14).trans (by
    rw [mul_pow,show 20=6+14 from rfl,pow_add]
    exact Nat.mul_le_mul_right _ u)

omit [Finite G] in
theorem large_element (C : Coroots L G) : ∃ t : G, orderOf t = Nat.card K - 1 := by
  let f := C.pinning.d.comp (MonoidHom.inl Kˣ Fˣ)
  have i : Function.Injective f := fun _ _ e => congrArg Prod.fst (C.pinning.faithful e)
  obtain ⟨z,h⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  exact ⟨f z,(orderOf_injective f i z).trans (h.trans (Nat.card_units K))⟩

variable [Nontrivial G]
include D

theorem square : Threshold.Square G := by
  obtain ⟨t,m⟩ := large_element C
  have y : Nat.card F ≤ Nat.card K :=
    Nat.card_le_card_of_injective _ (algebraMap F K).injective
  have u := D.order.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ y) 7)
  rw [←sq,←pow_mul] at u
  have r : orderOf t ≤ Threshold.height t :=
    (le_max_right _ _).trans (le_max_right _ _)
  have b : 2^40 ≤ Threshold.height t := le_max_left _ _
  exact ⟨t,u.trans (compare (by omega) b)⟩

theorem test (h : 2 < Nat.card K) : Threshold.Test G :=
  D.square.of_bound (Index.aut_pair ((C.pinned h).pair))

end Gallery

def Covered (T : Type v) [Group T] : Prop :=
  ∃ (K F : Type v) (_ : Field K) (_ : Field F) (_ : Algebra F K) (_ : Finite K) (_ : Finite F)
    (L : Edge F K) (C : Coroots L T), 2 < Nat.card K ∧ Nonempty (Gallery C)

theorem Covered.pinned (h : Covered G) : Pinned G := by
  obtain ⟨K,F,_,_,_,_,_,L,C,s,_⟩ := h
  exact C.pinned s

theorem Covered.test [Finite G] [Nontrivial G] (h : Covered G) : Threshold.Test G := by
  obtain ⟨K,F,_,_,_,_,_,L,C,s,⟨D⟩⟩ := h
  exact D.test s

end QIso.Supplement.Hexagon
