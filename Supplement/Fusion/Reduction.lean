import Supplement.Search
import Supplement.Fusion.Cosets

/-!
# Using two-generation for the remaining automorphism bound
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement
universe v

theorem RemainingBases.test (a : RemainingBases.{v}) (p : PairInput.{v}) :
    SimpleOrderInput.{v} :=
  a.test_of_bound fun T _ _ _ na other cl => Index.aut_pair (p.residual T na other cl)

theorem Inputs.of_fusion (bases : RemainingBases.{v}) (two : PairInput.{v})
    (out : SchreierInput.{v}) : Inputs.{v} :=
  of_simple_order bases.order two out (bases.test two)

end QIso.Supplement
