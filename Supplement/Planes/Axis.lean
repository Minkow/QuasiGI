import Supplement.Planes.Blocks

/-!
# Choosing one incident edge recovers a vertex map

Only equality of subgroups is required on overlaps. No scalar
or field automorphism has to be chosen consistently between
two edges.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe v
variable {K G : Type v} [Field K] [Group G]

namespace A2
open _root_.Matrix
variable {i j k l : Fin 3}

open AxisMap

theorem line_image (f : SL(3,K) →* G) (h : SL(2,K) →* SL(3,K)) (p : i ≠ j)
    (a : ∀ t, h ((std K).X t) = BlockTest.move K p t)
    (b : ∀ t, h ((std K).Y t) = BlockTest.move K p.symm t) (c : Bool) :
    U (f.comp h) c = line f p c := by
  cases c
  · apply le_antisymm
    · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
      change f (h ((std K).Y t)) ∈ root f p.symm
      rw [b]
      exact root_mem _ _ _
    rintro _ ⟨t,rfl⟩
    exact ⟨_,(std K).Y_mem t,congrArg f (b t)⟩
  apply le_antisymm
  · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    change f (h ((std K).X t)) ∈ root f p
    rw [a]
    exact root_mem _ _ _
  rintro _ ⟨t,rfl⟩
  exact ⟨_,(std K).X_mem t,congrArg f (a t)⟩

theorem Pair.vertex {A B : Bool → Subgroup G} (p : Pair K A B) :
    ∃ h : SL(2,K) →* G, ∀ b, U h b = A b := by
  obtain ⟨f,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := p
  · exact ⟨_,line_image f (left K) _ left_x left_y⟩
  exact ⟨_,line_image f (right K) _ right_x right_y⟩

end A2

end QIso.Supplement.SimplyLaced
