import Supplement.ShearRequests.Masks
import Supplement.MixedDimension.Receipt
import Supplement.ShearRequests.Projection
import Supplement.ShearRequests.Tree
import Supplement.MixedDimension.Order
import Quasigroup.ShearBillOrder

/-!
# Internal and outer digits in the same log
-/

/-!
## Interleave internal and outer calls at each representative
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.ShearRequests
open ShearBill DigitRequests
open Carry Wiring Tensor.Problem FlagScan PrimeCuts
open TerminalScan Shifts Short VectorModel Separation VectorChain PositionScan
universe u v
variable {G : Type u} [Group G] [Finite G] {Z : KernelScan.Output G}
    {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y] {U : List Y}
    {c d z L B H h a b : ℕ} {T : Stage G}
    (R : SmallMove.Room c L d z) (facts : ClassicalFacts.{u,u,u} c)
    (P : Parameters c d z L B) (cap : L^2 ≤ B)
    (large : 256*(PrimeCuts.allowance B z + 1)^3 < B*d^2)
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 295000
set_option synthInstance.maxSize 16700
open ShearPlan
variable (win : Space d z L B (scale L H))
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 365000

open DigitTrace

theorem joined_bound {I : Type*} {l : Prices} {f g : I → ℕ}
    (a : ∀ i, Log (f i) l) (v : ∀ i, Log (g i) l) {j : ℕ}
    (u : ∀ i, Bound (a i) j) (w : ∀ i, Bound (v i) j) (xs : List I) :
    Bound (joined a v xs) j := by
  induction xs with
  | nil => exact DigitRequests.empty
  | cons i xs ih =>
    rw [joined]
    exact (((u i).append (w i)).append ih).cast _

variable (i : Instance c d z L B H Z U T)
    (pol : Instance.Prime Z d z L B H T) (guide : PricedPolicy pol (prices d z L))

theorem replay_bound (keep : DigitRequests.Ready guide (rate d z L)) :
    Bound (ShearBill.replay R facts cap large i pol guide) (rate d z L) := by
  unfold ShearBill.replay
  apply Bound.cast
  apply joined_bound
  · intro g
    exact item_bound R facts cap large i g
  intro g
  unfold DigitTrace.used
  exact branch_bound _ _ _ _ _ _ _ _ keep _ _

end QIso.Supplement.ShearRequests

end

/-!
## A single restriction factor for both sets of digits
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.ShearRequests
open ShearBill DigitRequests
open PositionScan PrimeCuts Clifford DigitTrace CallCost
variable {n d z L c t a b h x y : ℕ}
set_option maxHeartbeats 1700000

theorem slots (r : FlagRun.Room x (FlagRun.size x)) :
    1 + available x ≤ 2^FlagRun.size x := by
  have a : 2 ≤ FlagRun.size x := le_trans (by decide) r.base
  have b : available x ≤ x := by
    unfold available
    refine (Nat.mul_le_mul_right _ a).trans ?_
    rw [←pow_succ']
    exact (Nat.pow_le_pow_right r.pos (by decide : 3 ≤ 10)).trans r.large
  exact le_trans (by omega : 1 + available x ≤ x+2) r.exponent

theorem digits_bound (r : FlagRun.Room x (FlagRun.size x))
    (visited : a ≤ available x*t) (old : t+b ≤ 2^h) :
    t+(a+b) ≤ 2^(h+FlagRun.size x) := by
  rw [pow_add,Nat.mul_comm]
  have p := (Nat.le_add_right t b).trans old
  refine le_trans ?_ (Nat.mul_le_mul_right _ (slots r))
  rw [add_mul,one_mul]
  have q := visited.trans (Nat.mul_le_mul_left _ p)
  omega

theorem precise (r : FlagRun.Room (L*d) (FlagRun.size (L*d)))
    (visited : a ≤ available (L*d)*t) (old : t+b ≤ 2^h)
    (p : Log (a+b) (prices d z L)) (w : Bound p (rate d z L)) :
    total t p ≤ 2^(h+2*L*d^2/z+1+FlagRun.size (L*d)+112*units (L*d)) := by
  have pos := r.pos.trans_le (ShearPlan.width r)
  have c := accumulated (i := 2*L*d^2/z) (h := units (L*d)) (x := p)
    w (pos.trans_le (linear pos)) (digits_bound r visited old)
  refine c.trans_eq ?_
  congr 1
  omega

theorem extended (r : FlagRun.Room (L*d) (FlagRun.size (L*d)))
    (visited : a ≤ available (L*d)*t) (old : t+b ≤ 2^h)
    (p : Log (a+b) (prices d z L)) (w : Bound p (rate d z L)) :
    total t p ≤ 2^(h+2*L*d^2/z+1+113*units (L*d)) := by
  have u := (ShearPlan.width r).trans (linear (r.pos.trans_le (ShearPlan.width r)))
  exact (precise r visited old p w).trans (Nat.pow_le_pow_right (by decide) (by omega))

end QIso.Supplement.ShearRequests

end

/-!
## Count internal and outer calls on the unchanged position comparison
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.ShearRequests
open ShearBill DigitRequests
open DigitTrace CallCost
open AxisPlan
open PositionScan
open TerminalScan VectorChain VectorModel Short Shifts PrimeCuts
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction
open FlagScan Finest SmallMove RootScan
universe u v
variable {G : Type u} [Group G] [Finite G] {Y : Type v} [MulAction G Y]
    [DecidableEq Y] [Finite Y] {I : Type u} [Fintype I]
    {K C n c L H j : ℕ} {ε : ℝ} (big : 2 ≤ n)
    (s : Setup K C c L n ε) (lp : 0 < L)
    (D : I → Input G) (A : ∀ i, Deck (D i).V) (S : List G) (gen : groupOf S = ⊤)
    (O : Deck I) (U : List Y) (T : Stage G)
    (facts : ClassicalFacts.{u,u,u} c)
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
/-- Both estimates use a single instance, policy and size inequality.
The second log inserts the internal digits before the outer digits at
each representative. Its outer projection uses the data produced by
the same shear plan. Charge the terminal part exactly once. -/
def Comparison : Prop :=
    let d := costLog n
    let z := tableZ n ε
    let B := j+L^2
    let Z := KernelScan.solve D A S gen O U (2^(H*d)) d z L B s.localRoom
      facts.primitive vol base deg
    ∃ i : Instance c d z L B H Z U T,
      ∃ wide : 256*(PrimeCuts.allowance B z + 1)^3 < B*d^2,
        DigitRequests.Outer s D A O U T facts vol distinct sol i wide ∧
        let data := ShearPlan.data s.localRoom facts (Nat.le_add_left _ _) wide i
        let o := receipt D A O s.localRoom facts vol distinct sol i data wide
        let k := digits s.localRoom facts (Nat.le_add_left _ _) wide i
        let pol := selected D A O s.localRoom facts vol distinct sol i wide
        let g := attachFees (trackPolicy D A O s.localRoom facts vol distinct sol i wide)
          (LayerBill.perDigit D A O s.localRoom facts vol distinct sol i wide)
        let w := replay s.localRoom facts (Nat.le_add_left _ _) wide i pol g
        let x := internal s.localRoom facts (Nat.le_add_left _ _) wide i
        let y := DigitTrace.actual D A O s.localRoom facts vol distinct sol i data wide
        Split Z.cut.lists.1.length w x y ∧
          total o.terminal w = total 0 x + total o.terminal y ∧
          k ≤ available (L*d) * o.terminal ∧
          w.fees.length = k + o.digits ∧
          w.detail.requests ≤ w.fees.sum ∧
          w.detail.work ≤ 2^(22*units (L*d))*w.detail.requests ∧
          w.detail.requests ≤ (k+o.digits)*2^(2*L*d^2/z+39*units (L*d)) ∧
          w.detail.work ≤ (k+o.digits)*2^(2*L*d^2/z+61*units (L*d)) ∧
          total o.terminal w ≤ 2^(PositionScan.exponent L c d z + 2*L*d^2/z + 1 +
            FlagRun.size (L*d) + 112*units (L*d)) ∧
          (total o.terminal w : ℝ) ≤ 2^(DigitRequests.coefficient L c 113*(Real.logb 2 n)^((2:ℝ)-ε))

include lp distinct sol tiny bs group_cost position_cost big
theorem at_order (sm : ε < margin C) (size : Factors.PrimitiveSize.{u})
    (ready : AxisPlan.Fits K C n ε) :
    Comparison (j := j) s D A S gen O U T facts vol distinct sol base deg := by
  obtain ⟨i,wide,outer⟩ := DigitRequests.at_order big s lp D A S gen O U T facts vol
    distinct sol tiny base deg bs group_cost position_cost sm size ready
  refine ⟨i,wide,outer,?_⟩
  intro data o k pol g w x y
  have eq := projection s.localRoom facts (Nat.le_add_left _ _) wide i pol g
  have bound := digit_limit s.localRoom facts (Nat.le_add_left _ _) wide i pol
  have old := (i.capped data pol size facts.primitive).2.2
  have live := replay_bound s.localRoom facts (Nat.le_add_left _ _) wide i pol g
    (LayerRequests.digit D A O s.localRoom facts vol distinct sol i wide)
  have a := DigitRequests.Bound.totals (x := w) (i := 2*L*costLog n^2/tableZ n ε)
    (j := units (L*costLog n)) live
  exact ⟨eq,eq.total _,bound,w.length,w.detail.fits,w.detail.limit,a.1,a.2,
    precise i.chart.price.room bound old w live,
    DigitRequests.translate big i.params sm s.budget
      (extended i.chart.price.room bound old w live)⟩

end QIso.Supplement.ShearRequests

end
