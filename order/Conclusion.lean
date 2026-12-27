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
