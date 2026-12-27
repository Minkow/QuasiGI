import Supplement.RootOrder.Interior
import Supplement.RootSplit.Exclusion

/-!
# Three equivalent ways to specify the positive roots

For fixed coroot data the order divisibility with the
reflection conditions, the open-interval laws and the
existence of a positive subgroup are equivalent. Any such
subgroup is forced.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open MulAction

variable [Algebra F K] {L : Edge F K} {C : Coroots L G}
variable [Finite G] [Finite K] [Finite F]

theorem positive_iff_relations : PositiveOrder C ↔ Relations C :=
  ⟨fun h => h.relations,fun h => h.gallery.order_input⟩

theorem gallery_iff_relations : Nonempty (Gallery C) ↔ Relations C :=
  ⟨fun ⟨D⟩ => D.order_input.relations,fun h => ⟨h.gallery⟩⟩

theorem Gallery.positive_unique (D : Gallery C) : D.U = C.tail true 0 := by
  have m := D.size.trans_eq D.order_input.relations.cardinal.symm
  exact (Subgroup.eq_of_le_of_card_ge D.all_roots m).symm

theorem Gallery.split_explicit {C : Coroots (Edge.split F) G} (D : Gallery C)
    (s : 2 < Nat.card F) : ExplicitModel G :=
  D.order_input.relations.split_explicit s

theorem Gallery.cubic_explicit {h : Module.finrank F K = 3} {C : Coroots (Edge.cubic h) G}
    (D : Gallery C) : ExplicitModel G := D.order_input.relations.cubic_explicit

end QIso.Supplement.Hexagon
