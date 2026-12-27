import Supplement.RootSystem.Descent
import Supplement.RootSystem.Omit

/-!
# Folding a right reflection

Factor a positive element at the chosen simple pair.
The complement and the simultaneous diagonal group can pass
through the reflection, leaving one field parameter.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.RootSystem
open Hexagon Subgroup SimplyLaced Panels
universe u v w
variable {I : Type u} {R : Type w} {K : I → Type v} [∀ i, Field (K i)]
  {G : Type v} [Group G] {P : Frame I K G}

namespace Chart
variable (D : Chart P R) [Fintype R]

abbrev B := D.U ⊔ torus P

theorem normalizes : D.B ≤ D.U.normalizer := sup_le le_normalizer D.torus_normalizes

theorem parts {b : G} (m : b ∈ D.B) :
    ∃ u ∈ D.U, ∃ t ∈ torus P, u*t = b := by
  change b ∈ (↑(D.U ⊔ torus P) : Set G) at m
  rw [coe_mul_of_right_le_normalizer_left _ _ D.torus_normalizes] at m
  exact Set.mem_mul.mp m

theorem in_B (i : I) (t : K i) : (P.axis i).X t ∈ D.B :=
  mem_sup_left (D.positive i ((P.axis i).X_mem t))

variable [Finite G]

omit [Fintype R] in
include D in
theorem turns (i : I) : (P.axis i).s ∈ (torus P).normalizer :=
  mem_normalizer_fintype fun _ h => D.conjugate i h

theorem fold (i : I) (b : G) (m : b ∈ D.B) :
    ∃ t : K i, ∃ c ∈ D.B, b * (P.axis i).s = (P.axis i).X t * (P.axis i).s * c := by
  obtain ⟨u,k,g,h,rfl⟩ := D.parts m
  obtain ⟨a,y,f,rfl⟩ := D.factor i k
  have v : (P.axis i).s⁻¹*y*(P.axis i).s ∈ D.rest i :=
    move_mem.mp ((D.rest_fixed i).ge f)
  have t : (P.axis i).s⁻¹*g*(P.axis i).s ∈ torus P :=
    move_mem.mp ((move_iff.mpr (D.turns i)).ge h)
  refine ⟨a,_,D.B.mul_mem (mem_sup_left (D.rest_le i v)) (mem_sup_right t),?_⟩
  group

end Chart

end QIso.Supplement.RootSystem
