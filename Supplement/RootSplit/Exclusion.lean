import Supplement.RootSplit.Conclusion
import Supplement.Residual

/-!
# Exclusions in the search hypotheses

The only input beyond the pinning and reflection data is
the open-interval law for the six positive roots. The action
and character estimates are consequences of the presentation.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open Multiplicative

variable [Finite G] [Finite F]
namespace Relations

theorem split_explicit {C : Coroots (Edge.split F) G} (R : Relations C)
    (s : 2 < Nat.card F) : ExplicitModel G :=
  Or.inr (Or.inr (Or.inr (Or.inl (R.split_model s))))

theorem cubic_explicit [Algebra F K] [Finite K] {h : Module.finrank F K = 3}
    {C : Coroots (Edge.cubic h) G} (R : Relations C) : ExplicitModel G :=
  Or.inr (Or.inr (Or.inr (Or.inl R.cubic_model)))

end Relations

end QIso.Supplement.Hexagon
