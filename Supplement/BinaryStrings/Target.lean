import Supplement.BinaryStrings.Permute

/-!
# Reaching any ordered pair

After the first position is specified, the remaining
interchange fixes it and chooses the second position.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Equiv
open CentralCoordinates
open Node ShortPair Multiplicative
variable {F G : Type v} [Field F] [Group G] {P : Frame F F G}
namespace Data.Family
variable {T : Data P} (r : T.Family) (s : Split P)
  [CharP F 2] [Finite F] [Finite G] [IsSimpleGroup G]

theorem target (i : Slot) :
    ∃ (σ : Perm Slot) (g : G), (r.coords s).Carries σ g ∧ σ .last = i := by
  cases i
  · exact ⟨_,_,Array.Carries.one _,rfl⟩
  · exact ⟨_,_,r.swapC s,rfl⟩
  exact ⟨_,_,(r.swapD s).mul (r.swapC s),rfl⟩

theorem ordered {i j : Slot} (n : i ≠ j) :
    ∃ (σ : Perm Slot) (g : G), (r.coords s).Carries σ g ∧ σ .last = i ∧ σ .middle = j := by
  obtain ⟨σ,g,h,t⟩ := r.target s i
  obtain ⟨k,rfl⟩ := σ.surjective j
  cases k
  · exact (n t.symm).elim
  · exact ⟨σ,g,h,t,rfl⟩
  exact ⟨_,_,h.mul (r.swapD s),t,rfl⟩

end Data.Family

end QIso.Supplement.TwoLengths
