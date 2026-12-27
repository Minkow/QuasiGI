import Supplement.OctagonOuter.Price
import Supplement.Index.Least
import Supplement.Threshold.Tests

/-!
# A separate automorphism order test

For the primitive linear reduction it suffices to restrict a
least-degree action to the Suzuki end. This route uses neither
the independent shears nor the two-generator construction.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon MulAction
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F} {P : Link S G}

theorem Covered.test [Finite G] [IsSimpleGroup G] (h : Covered G) : Threshold.Test G := by
  obtain ⟨K,_,_,_,R,L,D⟩ := h
  obtain ⟨Y,_,φ,i,t⟩ := Index.least G
  have u := (Suzuki.degree R (φ.comp L.B.j) (i.comp L.B.faithful)).trans_eq t
  have v : Nat.card K ≤ Threshold.height (1 : G) :=
    u.trans ((le_max_left _ _).trans (le_max_right _ _))
  exact ⟨1,D.automorphisms.trans ((Nat.pow_le_pow_left v _).trans
    (Nat.pow_le_pow_right (Nat.card_pos.trans_le v) (by decide : 30 ≤ 40)))⟩

end QIso.Supplement.Octagon
