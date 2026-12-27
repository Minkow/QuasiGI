import Supplement.TwoLengths.Split
import Supplement.TwoLengths.Twisted

/-!
# Presentations on a path of type F4

The criterion uses the rank-four relative roots. In the
quadratic case the two short fields have degree two over
the ground field. No test by group name is used.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node
variable {F K G : Type v} [Field F] [Field K] [Group G]

def Presented (G : Type v) [Group G] : Prop :=
  (∃ (F : Type v) (_ : Field F) (_ : Finite F) (P : Frame F F G), Nonempty (Data P) ∧
    Split P) ∨
  (∃ (F K : Type v) (_ : Field F) (_ : Field K) (_ : Algebra F K) (_ : Finite F)
    (_ : Finite K) (P : Frame F K G), Nonempty (Data P) ∧ Module.finrank F K = 2 ∧
      (axes P).Twisted)

namespace Presented
variable [Finite G] [IsSimpleGroup G] (h : Presented G)
include h

theorem pair : ∃ x y : G, closure {x,y} = ⊤ := by
  rcases h with ⟨F,_,_,P,⟨T⟩,a⟩ | ⟨F,K,_,_,_,_,_,P,⟨T⟩,d,a⟩
  · exact T.split_pair a
  exact T.twisted_pair d a

theorem covered : Panels.Covered G := by
  rcases h with ⟨F,_,_,P,⟨T⟩,a⟩ | ⟨F,K,_,_,_,_,_,P,⟨T⟩,_,a⟩
  · exact T.split_covered a
  exact T.twisted_covered a

theorem outer : IsSolvable (Factors.Out G) := h.covered.solvable

end Presented

end QIso.Supplement.TwoLengths
