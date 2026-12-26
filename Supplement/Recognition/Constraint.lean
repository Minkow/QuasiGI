import Supplement.Recognition.PolarPairs

/-!
# A singular representative for a nonzero constraint

If a singular vector detected by the functional is in the radical,
adjust along that vector. Otherwise the radical loses two dimensions
and there is still a hyperbolic plane for the correction.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {U W : Submodule K V} {x y z r : V}

theorem realize_singular [Finite V] [Finite K] (hi : 7 ≤ finrank K V)
    (O : Model K V) (d : finrank K U ≤ 3) (f : Dual K V)
    (m : x ∈ U) (h : Singular O x) (n : f x ≠ 0) :
    ∃ y ∉ U, Singular O y ∧ ∀ t ∈ U, O.B y t = f t := by
  by_cases a : ∀ z ∈ U, O.B x z = 0
  · obtain ⟨v,e⟩ := represents O.B f
    have p : O.B v x ≠ 0 := by rwa [←e] at n
    let u := (O.B v x)⁻¹ • x
    have s : Singular O u := h.scale _
    have b : O.B v u = 1 := by rw [O.B.scale,inv_mul_cancel₀ p]
    obtain ⟨c,t,k,l⟩ := O.adjust s.1 s.2 b
    have orth : u ∈ perp O.B U := (perp O.B U).smul_mem _ a
    refine ⟨_,fun i => one_ne_zero (t.symm.trans (O.B.flip_zero (orth _ i))),⟨k,l⟩,?_⟩
    intro z j
    rw [O.B.add_left,O.B.scale_left,orth _ j,mul_zero,add_zero,←e]
    rfl
  push Not at a
  obtain ⟨z,i,g⟩ := a
  have l := radical_bound O.B U m i h.1 g
  obtain ⟨v,o,b,q,k⟩ := realize_with O U (spare_of_radical O U (by omega)) 0 f
  exact ⟨v,o,⟨b.trans (origin O).1,q.trans (origin O).2⟩,k⟩

end QIso.Supplement.Recognition
