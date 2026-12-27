import Supplement.LowPolar.Split
import Supplement.SparePlane

/-!
# Room at a singular line in a four-space

In dimension four retain the split cases with matrix field of order
greater than two. The binary symplectic four-space is deliberately
excluded. Every larger dimension keeps the original hypotheses.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Isometry
open Polar hiding step
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z : V} {W : Submodule K V}

def PolarRange (O : Model K V) : Prop :=
  5 ≤ finrank K V ∨ (finrank K V = 4 ∧ LowPolar.SplitCase O ∧ 2 < Nat.card K)

namespace PolarRange
variable (r : PolarRange O)
include r

theorem dim : 4 ≤ finrank K V := by
  rcases r with h | ⟨h,_⟩ <;> omega

variable [Finite K] [Finite V]

theorem complement (P : Pair O) : Nonempty (Pair P.residual) := by
  have e := P.rank
  rcases r with h|⟨h,s,_⟩
  · exact PolarIndex.pair _ (by omega)
  exact LowPolar.split_pair (s.imp id fun t v => t v.val) (by omega)

theorem spare (x : V) :
    ∃ P : Pair O, P.u ∈ perp O.B (K ∙ x) ∧ P.v ∈ perp O.B (K ∙ x) := by
  have l := size_line K x
  rcases r with h|⟨h,s,_⟩
  · exact Isometry.spare O _ (by omega)
  letI : FiniteDimensional K V := Module.Finite.of_finite
  obtain ⟨W,b,k,t⟩ := regular_part O.B (K ∙ x)
  have n := Submodule.finrank_mono
    (show perp O.B (K ∙ x) ⊓ (K ∙ x : Submodule K V) ≤ K ∙ x from inf_le_right)
  have u : LowPolar.SplitCase (restriction O W k) := s.imp id fun v y => v y.val
  obtain ⟨P⟩ := LowPolar.split_pair u (by omega)
  exact ⟨⟨P.u.val,P.v.val,P.uu,P.vv,P.vu,P.qu,P.qv⟩,b P.u.property,b P.v.property⟩

end PolarRange

end QIso.Supplement.Recognition
