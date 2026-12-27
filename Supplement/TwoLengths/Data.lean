import Supplement.TwoLengths.Fields

/-!
# Root data on the rank-four lattice

The root subgroups are indexed by vectors. Only their values
at roots matter. Besides the simple groups and reflection
action, require the positive commutator inclusions by height.
Parameter maps at nonsimple roots are unnecessary here.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node
variable {F K G : Type v} [Field F] [Field K] [Group G]

structure Data (P : Frame F K G) where
  U : V → Subgroup G
  pos : ∀ i, U (V.e i) = P.pos i
  neg : ∀ i, U (-V.e i) = P.neg i
  action : ∀ i x, x.root → move (P.axis i).s (U x) = U (V.s i x)
  upper : ∀ x y : Positive,
    ⁅U x.val,U y.val⁆ ≤ ⨆ z : Positive,
      ⨆ (_ : Positive.height x < Positive.height z ∧ Positive.height y < Positive.height z),
        U z.val

namespace Data
variable {P : Frame F K G} (T : Data P)

def chart (h : Multipliers P) : RootSystem.Chart P Positive where
  A x := T.U x.val
  Z x := T.U (-x.val)
  base := Positive.simple
  step := Positive.reflect
  ht := Positive.height
  plus := T.pos
  minus := T.neg
  pivot := Positive.fixed
  upper := by
    intro i x t
    rw [T.action i _ x.property.1,Positive.moves t]
  lower := by
    intro i x t
    rw [T.action i _ x.property.1.neg,V.reflect_neg,Positive.moves t]
  least := Positive.least
  descend := Positive.descent
  scales := h
  collect := T.upper

def order {F K : Type v} (x : Positive) := if x.val.long then Nat.card F else Nat.card K

theorem size (h : Multipliers P) (x : Positive) :
    Nat.card (T.U x.val) = order (F := F) (K := K) x := by
  refine (T.chart h).reduce (m := fun y => Nat.card (T.U y.val) = order (F := F) (K := K) y)
    ?_ ?_ x
  · intro i
    change Nat.card (T.U (V.e i)) = order (F := F) (K := K) (Positive.simple i)
    rw [T.pos,Panels.Frame.pos,Axis.pos_card]
    cases i <;> norm_num [order,Positive.simple,V.e,V.long,V.norm,At]
  intro y i n e
  change Nat.card (T.U (Positive.reflect i y).val) =
    order (F := F) (K := K) (Positive.reflect i y) at e
  change y ≠ Positive.simple i at n
  rw [Positive.moves n,←T.action _ _ y.property.1,move_card,order,Positive.preserves] at e
  exact e

end Data

end QIso.Supplement.TwoLengths
