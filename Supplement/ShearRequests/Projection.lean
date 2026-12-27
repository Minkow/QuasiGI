import Quasigroup.ShearBillMerge
import Quasigroup.ShearBillNumeric
import Quasigroup.DigitTraceReceipt

/-!
# The outer trace inside the joint comparison

A row consists of the internal list and then the outer list for one
representative, either of which may be empty.  Projecting the rows
recovers the two ordered fee lists.  Matrix requests and internal work
are read from the bills themselves, not reconstructed from fee maxima.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.ShearRequests
open DigitTrace ShearBill MatrixCost
universe v
variable {l : Prices} {n m j k b : ℕ}
set_option maxHeartbeats 1800000

private def count (a : Bill n b) : ℕ × ℕ := (a.requests,a.work)

private theorem retain {e : Bill j b = Bill k b} (a : Bill k b) (h : j = k) :
    count (e.mpr a) = count a := by
  cases h
  rfl

private def charges (a : Log n l) : ℕ × ℕ × ℕ := (a.fees.sum,count a.detail)

private theorem charges_append (a : Log n l) (w : Log m l) :
    charges (a.append w) = charges a + charges w := by
  unfold charges Log.append
  rw [retain _ List.sum_append,List.sum_append]
  rfl

variable {I : Type v} {f g : I → ℕ} (a : ∀ i, Log (f i) l) (w : ∀ i, Log (g i) l)

/-- Take just one of the two lists at each representative. -/
def collect (xs : List I) : Log ((xs.map f).sum) l where
  fees := xs.flatMap fun i => (a i).fees
  length := by simp only [List.length_flatMap,Log.length]
  limited u h := by
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    exact (a i).limited _ hi
  detail := flatBill xs (fun i => (a i).fees) (fun i => (a i).detail)

private theorem charges_cons (i : I) (xs : List I) :
    charges (collect a (i::xs)) = charges (a i) + charges (collect a xs) := by
  dsimp only [charges, collect]
  rw [flatBill,retain _ (by rw [List.flatMap_cons]),retain _ List.sum_append]
  rw [List.flatMap_cons,List.sum_append]
  rfl

private theorem charges_joined (xs : List I) :
    charges (joined a w xs) = charges (collect a xs) + charges (collect w xs) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [joined]
    change charges (((a i).append (w i)).append (joined a w xs)) = _
    rw [charges_append,charges_append,ih,charges_cons,charges_cons,add_add_add_comm]

/-- Each index in the representative list contributes exactly one row.
The two projections retain call order, not just the multiset of charges. -/
structure Split (r : ℕ) (all : Log (n+m) l) (x : Log n l) (y : Log m l) : Prop where
  rows : ∃ t : List (List ℕ × List ℕ), t.length = r ∧
    all.fees = t.flatMap (fun p => p.1 ++ p.2) ∧
    x.fees = t.flatMap Prod.fst ∧ y.fees = t.flatMap Prod.snd
  fees : all.fees.sum = x.fees.sum + y.fees.sum
  requests : all.detail.requests = x.detail.requests + y.detail.requests
  work : all.detail.work = x.detail.work + y.detail.work

theorem Split.total {r : ℕ} {all : Log (n+m) l} {x : Log n l} {y : Log m l}
    (h : Split r all x y) (t : ℕ) :
    ShearBill.total t all = ShearBill.total 0 x + ShearBill.total t y := by
  unfold ShearBill.total
  have := h.fees
  have := h.requests
  have := h.work
  omega

theorem partition (xs : List I) :
    Split xs.length (joined a w xs) (collect a xs) (collect w xs) := by
  have h := charges_joined a w xs
  refine ⟨?_,congrArg Prod.fst h,congrArg (fun p => p.2.1) h,congrArg (fun p => p.2.2) h⟩
  refine ⟨xs.map (fun i => ((a i).fees,(w i).fees)), List.length_map _, ?_, ?_, ?_⟩
  · clear h
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [joined]
      change ((a i).fees ++ (w i).fees) ++ (joined a w xs).fees = _
      rw [ih]
      rfl
  · rw [List.flatMap_map]
    rfl
  · rw [List.flatMap_map]
    rfl

end QIso.Supplement.ShearRequests

end

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.ShearRequests
open ShearBill
open Carry Wiring Tensor.Problem FlagScan PrimeCuts
open TerminalScan Shifts Short VectorModel Separation VectorChain PositionScan
universe u v
variable {G : Type u} [Group G] [Finite G] {Z : KernelScan.Output G}
    {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y] {U : List Y}
    {c d z L B H h a b : ℕ} {T : Stage G}
    (R : SmallMove.Room c L d z) (facts : ClassicalFacts.{u,u,u} c)
    (cap : L^2 ≤ B)
    (large : 256*(PrimeCuts.allowance B z + 1)^3 < B*d^2)
set_option synthInstance.maxSize 16700
open ShearPlan
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 365000

open DigitTrace

variable (i : Instance c d z L B H Z U T)
    (pol : Instance.Prime Z d z L B H T) (guide : PricedPolicy pol (prices d z L))

def internal : Log (digits R facts cap large i) (prices d z L) :=
  collect (f := fun g => (item R facts cap large i g).used)
    (fun g => (item R facts cap large i g).log) Z.cut.lists.1

/-- The outer projection is exactly the previous trace of the same instance.
This statement is uniform in the policy, including histories with failures. -/
theorem projection :
    Split Z.cut.lists.1.length (replay R facts cap large i pol guide)
      (internal R facts cap large i)
      (DigitTrace.inspect i (data R facts cap large i) pol guide) := by
  let v := data R facts cap large i
  let y := terminals i.deg i.base (by positivity) i.ac T i.chart i.limit v
  let h := partition (f := fun g => (item R facts cap large i g).used)
    (g := fun g => (LiftMeter.traces i.deg i.base (by positivity) i.ac.toReady T i.mass pol y g).calls)
    (fun g => (item R facts cap large i g).log)
    (DigitTrace.used i.deg i.base (by positivity) i.ac.toReady T i.mass pol y guide)
    Z.cut.lists.1
  exact ⟨h.rows,h.fees,h.requests,h.work⟩

end QIso.Supplement.ShearRequests

end
