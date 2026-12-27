import Supplement.ShearRequests.Tree
import Quasigroup.ShearBillWalk
import Quasigroup.ShearBillBatch
import Quasigroup.ShearBillBoard
import Quasigroup.ShearBillTicket

/-!
# The mask traversal at a representative
-/

/-!
## A mask walk follows only the visited branches
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.ShearRequests
open ShearBill DigitRequests
open DigitTrace LiftMeter Shifts Short Glue Schreier
universe u v w z
variable {G : Type u} [Group G] {n m : ℕ} {l : Prices}
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 14500

open Soluble MaskMeter
variable {X : Type v} {k : ℕ} (f : Routine G X) (bill : ∀ u S U, Docket l k (f u S U).leaves)

variable {j : ℕ}

omit [Group G] in
theorem seq_bound (w : ∀ u S U, Limited (bill u S U) j) (s : State G) (U : List (List X)) :
    Limited (ShearBill.sequence f bill s U) j := by
  induction U generalizing s with
  | nil =>
    rw [ShearBill.sequence]
    apply Limited.transport
    · rw [Soluble.sequence]
    exact Limited.empty
  | cons v U ih =>
    rcases s with _ | ⟨g,S⟩
    · rw [ShearBill.sequence]
      apply Limited.transport
      · rw [Soluble.sequence]
      exact Limited.empty
    rw [ShearBill.sequence]
    apply Limited.transport
    · rw [Soluble.sequence]
    exact (w g S v).add (ih _)

theorem split_bound (w : ∀ u S U, Limited (bill u S U) j) (u : G) (B : Soluble.Plan G X) :
    Limited (ShearBill.split f bill u B) j := by
  unfold ShearBill.split
  apply Limited.transport
  · simp only [Soluble.divide,Soluble.gather,List.map_map,Function.comp_def]
  apply Limited.sum
  intro i
  exact seq_bound f bill w _ _

variable [MulAction G X] [DecidableEq X]
    (call : G → List G → X → State G × ℕ)
    (read : ∀ u S x, Docket l k (call u S x).2) (member : G → List G → Bool)

theorem walk_bound (w : ∀ u S x, Limited (read u S x) j)
    (i : ℕ) (u : G) (S : List G) (U : List X) :
    Limited (ShearBill.walk call read member i u S U) j := by
  induction i generalizing u S U with
  | zero => exact Limited.empty
  | succ i ih =>
    rw [ShearBill.walk]
    apply Limited.transport
    · rw [MaskMeter.walk]
    by_cases e : 1 < U.toFinset.card
    · rw [dif_pos e]
      apply Limited.transport
      · simp only [economical,if_pos e]
      · simp only [economical,if_pos e]
      exact split_bound _ _ ih _ _
    rw [dif_neg e]
    apply Limited.transport
    · simp only [economical,if_neg e]
    · simp only [economical,if_neg e]
    cases U with
    | nil => exact Limited.empty
    | cons x L => exact w u _ x

end QIso.Supplement.ShearRequests

end

/-!
## Comparisons on all masks at a representative
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.ShearRequests
open ShearBill DigitRequests

section Batch
open DigitTrace LiftMeter Shifts Short Glue Schreier
universe u v w z
variable {G : Type u} [Group G] {n m : ℕ} {l : Prices}
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 14500

open MaskMeter Coupled
variable {F : Type w} {C : Type z} {Y : Type v} {A : Type*}
    [Group F] [Group C] [MulAction G Y] [MulAction F Y] [MulAction C Y]
    [Fintype Y] [DecidableEq Y] (d : Data G F C Y) (m₀ : Methods G C Y A)
    {k : ℕ} (q : Measure m₀ n) (c e : Y → A)
    (read : ∀ S f h, Docket l k (q.apply S f h).2)

variable {j : ℕ} (w : ∀ S f h, Limited (read S f h) j)
include w

theorem mask_batch (u : G) (S : List G) (x : d.Label) :
    Limited (ShearBill.batch d m₀ q c e read u S x) j := by
  unfold ShearBill.batch
  apply Limited.transport
  · simp only [MaskMeter.batch,List.map_map,Function.comp_def]
  apply Limited.sum
  intro g
  exact w _ _ _

theorem all_masks (member : G → List G → Bool) (u : G) (S : List G) (U : List Y) :
    Limited (ShearBill.measured d m₀ q c e read member u S U) j := by
  unfold ShearBill.measured
  apply walk_bound
  exact mask_batch d m₀ q c e read w

end Batch

section Board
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

variable {n r p m : ℕ} (ac : Access Z b r p n) (table : TableFor Z b)
    (W : Board Z.cut.J) (fix : W.Fixed (VectorChain.kernel Z b))
    (O : Deck W.X) (q : Charts Z.cut.data.view.range h (L*d) a) (limit : W.degree ≤ h)

omit [Finite G] [Finite Y] in
theorem comparison_bound (U : List Y) (m : ℕ) :
    Limited (comparison R facts P cap large win ac table W fix O q limit U m) (rate d z L) := by
  letI := O.dec
  letI := table.property.left fix
  letI := table.property.right fix
  unfold comparison
  apply Limited.reserve
  apply all_masks
  intro S f g
  exact mask_bound _ _ _ _ _ _ _ _ _ S f g

end Board

section Ticket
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

variable (i : Instance c d z L B H Z U T)
    (pol : Instance.Prime Z d z L B H T)

theorem item_bound (g : G) :
    Limited (item R facts cap large i g) (rate d z L) := by
  unfold item
  apply comparison_bound

end Ticket

end QIso.Supplement.ShearRequests

end
