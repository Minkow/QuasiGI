import Supplement.Sections.Degree
import Supplement.Sections.Powers
import Supplement.FullDegree.Conclusion
import Supplement.Index.LinearDegree
import Supplement.Index.LineDegree
import Supplement.Simplicity.Linear
import Supplement.Simplicity.Polar

/-!
# A single section controls the order threshold

The subgroup mapping onto the section can be arbitrary. We prove
simplicity of the matrix section before using its minimum coset action.
For a line over a field of size at most three the fixed floor suffices. No extension of either action is used.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Sections
open Module Subgroup Overlap
universe u v w
variable {G : Type v} [Group G] {T : Type w} [Group T]

open Realization Polar
variable [Finite G] [IsSimpleGroup G]

theorem Occurs.restrict [Finite T] [IsSimpleGroup T] (a : Occurs T G) :
    ∃ (X : Type w) (_ : Finite X) (π : T →* Equiv.Perm X),
      Function.Injective π ∧ Nat.card X ≤ Threshold.height (1 : G) := by
  obtain ⟨X,i,π,k,e⟩ := Index.least T
  exact ⟨X,i,π,k,e.trans_le (a.le.trans (mu G))⟩

variable {K V : Type w} [Field K] [AddCommGroup V] [Module K V] [Finite K] [Finite V]

theorem Occurs.linear
    (a : Occurs (LinearQuotient K V) G) (d : 2 < finrank K V) :
    Fits G (Nat.card K) ((finrank K V - 1)*20) := by
  letI := Implementer.finiteLinear K V
  letI := Simplicity.linear_simple (by omega : 2 ≤ finrank K V) (Or.inl d)
  obtain ⟨X,_,π,i,h⟩ := a.restrict
  unfold Fits
  rw [pow_mul]
  exact Nat.pow_le_pow_left ((Index.Linear.projective_lower d π i).trans h) _

theorem Occurs.line
    (a : Occurs (LinearQuotient K V) G) (d : finrank K V = 2) :
    Fits G (Nat.card K) 19 := by
  apply line_power (base G)
  by_cases l : 3 < Nat.card K
  · letI := Implementer.finiteLinear K V
    letI := Simplicity.linear_simple d.ge (Or.inr l)
    obtain ⟨X,_,π,i,h⟩ := a.restrict
    exact (Index.line_lower d l π i).trans (Nat.mul_le_mul_left _ h)
  have := base G
  omega

theorem Occurs.polar {O : Model K V}
    (a : Occurs (Projectivization (fullGroup O)) G) (d : 9 ≤ finrank K V) :
    Fits G (Nat.card K) ((finrank K V - 3)*20 - 2) := by
  letI := Implementer.finiteLinear K V
  letI := Simplicity.polar_simple (by omega) O
  obtain ⟨X,_,π,i,h⟩ := a.restrict
  have b := (FullDegree.gain d π i).trans (Nat.mul_le_mul_left 16 h)
  exact polar_power Finite.one_lt_card b (by omega)

end QIso.Supplement.Sections
