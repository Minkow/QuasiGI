import Supplement.ShearRequests.Order
import Supplement.StandardSocles.Inputs
import Supplement.Ranking.Conclusion

/-!
# End-to-end statements under a single order estimate

The same comparisons, certificate readers and counts are used
for positive orders, including the small-order branch. The
quantitative conclusion does not claim a bound on bit operations.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.OrderBounds
open AllOrders SimpleOrders
universe u v w t

theorem search (orders : Residual.{0}) :
    let law := (Inputs.mk orders).laws
    ∀ᶠ n : ℕ in Filter.atTop, ∃ w : FibreScale.Ready n 40 Rebuilt.saving,
      ∀ P Q : Table (Fin n), Rebuilt.Specification law w P Q :=
  Inputs.concrete ⟨orders⟩

theorem finiteColors (orders : Residual.{0})
    (k : ℕ) {n : ℕ} (hn : 0 < n) :
    let law := (Inputs.mk orders).laws
    Guarantees.{u,v,w,t} (cutoff k) law n ∧
    Verification.Evidence.{w,t} (cutoff k) law n ∧
    Grids.Evidence.{w,t} (cutoff k) law n ∧
    Ranking.Evidence.{w,t} (cutoff k) law n ∧
    PrimeCuts.tableZ n Rebuilt.saving = Verification.orderCut n (10^12) ∧
    (cutoff k).bound n = (cutoff k).factor * Paper.ceiling n 40 (1/10^12) :=
  Inputs.finiteColors ⟨orders⟩ k hn

/-- A uniform sufficient statement, with no presentation-specific exclusions
beyond the alternating and classical families. -/
theorem from_nonclassical (orders : Nonclassical.{0})
    (k : ℕ) {n : ℕ} (hn : 0 < n) :
    let law := (Inputs.mk orders.residual).laws
    Guarantees.{u,v,w,t} (cutoff k) law n ∧
    Verification.Evidence.{w,t} (cutoff k) law n ∧
    Grids.Evidence.{w,t} (cutoff k) law n ∧
    Ranking.Evidence.{w,t} (cutoff k) law n ∧
    PrimeCuts.tableZ n Rebuilt.saving = Verification.orderCut n (10^12) ∧
    (cutoff k).bound n = (cutoff k).factor * Paper.ceiling n 40 (1/10^12) :=
  finiteColors orders.residual k hn

/-- Two action statements suffice even if the outer order bound is
restricted to the same socles as the base theorem. -/
theorem from_actions (b : StandardSocles.MinimalBase.{0})
    (o : StandardSocles.OutsideOuter.{0})
    (k : ℕ) {n : ℕ} (hn : 0 < n) :
    let law := (Inputs.mk (b.orders o).residual).laws
    Guarantees.{u,v,w,t} (cutoff k) law n ∧
    Verification.Evidence.{w,t} (cutoff k) law n ∧
    Grids.Evidence.{w,t} (cutoff k) law n ∧
    Ranking.Evidence.{w,t} (cutoff k) law n ∧
    PrimeCuts.tableZ n Rebuilt.saving = Verification.orderCut n (10^12) ∧
    (cutoff k).bound n = (cutoff k).factor * Paper.ceiling n 40 (1/10^12) :=
  finiteColors (b.orders o).residual k hn

end QIso.Supplement.OrderBounds

end

/-!
## Matrix requests with the same order input

The scale and the comparison data are still explicit. The finite-group
input supplies both the linear laws and the permutation estimate.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.OrderBounds
open SimpleOrders
open AxisPlan
open PositionScan
open TerminalScan VectorChain VectorModel Short Shifts PrimeCuts
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction
open FlagScan Finest SmallMove RootScan
universe u v
variable {G : Type u} [Group G] [Finite G] {Y : Type v} [MulAction G Y]
    [DecidableEq Y] [Finite Y] {I : Type u} [Fintype I]
    {K C n L H j : ℕ} {ε : ℝ} (orders : Residual.{u}) (big : 2 ≤ n)
    (s : Setup K C 40 L n ε) (lp : 0 < L)
    (D : I → Input G) (A : ∀ i, Deck (D i).V) (S : List G) (gen : groupOf S = ⊤)
    (O : Deck I) (U : List Y) (T : Stage G)
    (vol : PrimeCuts.volume D ≤ 2^(L*costLog n))
    (distinct : Function.Injective (fun i => (D i).p)) (sol : IsSolvable (start D))
    (tiny : Nat.card (start D) ≤ 2^(j*costLog n^2))
    (base : Sims.Base (⊤ : Subgroup G) U)
    (deg : Nat.card Y ≤ 2^(H*costLog n)) (bs : T.board.degree ≤ 2^(H*costLog n))
    (group_cost : j+L^2 ≤ envelope K C (tableZ n ε) (costLog n))
    (position_cost : scale L H ≤ envelope K C (tableZ n ε) (costLog n))
set_option synthInstance.maxSize 15200

set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 390000

include lp distinct sol tiny bs group_cost position_cost big
theorem position (sm : ε < margin C) (ready : AxisPlan.Fits K C n ε) :
    ShearRequests.Comparison (j := j) s D A S gen O U T (Inputs.mk orders).laws.classicalGroups
      vol distinct sol base deg :=
  ShearRequests.at_order big s lp D A S gen O U T (Inputs.mk orders).laws.classicalGroups
    vol distinct sol tiny base deg bs group_cost position_cost sm (Inputs.mk orders).laws.permutation ready

end QIso.Supplement.OrderBounds

end
