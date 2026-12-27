import Supplement.RootCone.Estimates

/-!
# An intrinsic threshold without extra root data

The degree bound is already enough to discharge the numerical
test at every field size. Larger fields also give the stronger
comparison used in the almost simple component estimate.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Fusion Threshold Overlap
open Node
variable {F K G : Type v} [Field F] [Field K] [Group G]
variable [Finite G] [IsSimpleGroup G]

namespace Presented

theorem index_bound (h : Presented G) :
    Nat.card (MulAut G) ≤ leastIndex G ^ 24 := by
  suffices ∃ q : ℕ, Line G (q^5) ∧ Nat.card (MulAut G) ≤ q^120 by
    obtain ⟨q,l,b⟩ := this
    apply b.trans
    exact (show q^120 = (q^5)^24 from pow_mul _ 5 24).le.trans (Nat.pow_le_pow_left l.minimum _)
  rcases h with ⟨F,_,_,P,⟨T⟩,c⟩ | ⟨F,K,_,_,_,_,_,P,⟨T⟩,d,c⟩
  · obtain ⟨l,b⟩ := T.split_bound c
    exact ⟨Nat.card F,l,b.trans (Nat.pow_le_pow_right Nat.card_pos (by decide))⟩
  exact ⟨Nat.card F,T.twisted_bound d c⟩

theorem test (h : Presented G) : Test G := by
  have m : leastIndex G ≤ height (1 : G) := (le_max_left _ _).trans (le_max_right _ _)
  have u : 0 < height (1 : G) := lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^40) (le_max_left _ _)
  exact ⟨1,h.index_bound.trans ((Nat.pow_le_pow_left m _).trans
    (Nat.pow_le_pow_right u (by decide)))⟩

end Presented

namespace Data
variable [Finite F]

theorem split_large {P : Frame F F G} (T : Data P) (c : Split P) (q : 8 ≤ Nat.card F) :
    Power G (Nat.card (MulAut G)) := by
  obtain ⟨l,b⟩ := T.split_bound c
  exact power_of_field l Nat.card_pos (e := 15) (by decide) (by decide)
    (le_trans (by decide : 2^15 ≤ 8^5) (Nat.pow_le_pow_left q _)) (by decide) b

theorem twisted_large [Finite K] [Algebra F K] {P : Frame F K G} (T : Data P)
    (d : Module.finrank F K = 2) (c : (axes P).Twisted) (q : 32 ≤ Nat.card F) :
    Power G (Nat.card (MulAut G)) := by
  obtain ⟨l,b⟩ := T.twisted_bound d c
  exact power_of_field l Nat.card_pos (e := 23) (by decide) (by decide)
    (le_trans (by decide : 2^23 ≤ 32^5) (Nat.pow_le_pow_left q _)) (by decide) b

end Data

end QIso.Supplement.TwoLengths
