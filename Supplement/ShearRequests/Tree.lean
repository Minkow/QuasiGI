import Supplement.MixedDimension.Log
import Quasigroup.ShearBillStack
import Supplement.MixedDimension.Policy
import Quasigroup.ShearBillPrices
import Supplement.ShearRequests.Layers
import Quasigroup.ShearBillTree
import Quasigroup.ShearBillMask

/-!
# The live rows of the flag search
-/

/-!
## Summing the logs over the same flag tree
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

open Stack
variable {X : Type v} {Y : Type w} {k : ℕ}

variable {j : ℕ}

def Limited (x : Docket l k n) (j : ℕ) := Bound x.log j

namespace Limited

theorem empty : Limited (Docket.empty l k n) j := DigitRequests.empty

theorem reserve {x : Docket l k n} (h : Limited x j) (e : n ≤ m) : Limited (x.reserve e) j := h

theorem add {x : Docket l k n} {y : Docket l k m} (h : Limited x j) (v : Limited y j) :
    Limited (x.add y) j := Bound.append h v

theorem sum {I : Type*} (L : List I) (f : I → ℕ) (x : ∀ i, Docket l k (f i))
    (w : ∀ i, Limited (x i) j) : Limited (Docket.sum L f x) j := by
  induction L with
  | nil => exact empty
  | cons i L ih => exact (w i).add ih

theorem nodes {I : Type*} [Fintype I] (f : I → ℕ) (x : ∀ i, Docket l k (f i))
    (w : ∀ i, Limited (x i) j) : Limited (Docket.nodes f x) j :=
  (sum _ f x w).reserve _

theorem transport {x : Docket l k m} {e : Docket l k n = Docket l k m}
    (eq : n = m) (w : Limited x j) : Limited (e.mpr x) j := by
  cases eq
  exact w

end Limited

theorem expand_bound (f : X → Search Y) (pay : ∀ x, Docket l k (f x).nodes)
    (root : Docket l k 1) (c : Instruction X Y)
    (w : ∀ x, Limited (pay x) j) (z : Limited root j) :
    Limited (ShearBill.expand f pay root c) j := by
  cases c with
  | stop => exact z
  | fork _ _ next => exact z.add (Limited.nodes _ _ (fun i => w (next i)))

theorem traverse_bound (D : Script X Y) (localFee : X → Docket l k 1)
    (w : ∀ x, Limited (localFee x) j) (n : ℕ) (x : X) :
    Limited (traverse D localFee n x) j := by
  induction n generalizing x with
  | zero => exact Limited.empty
  | succ n ih =>
    rw [ShearBill.traverse]
    exact expand_bound _ _ _ _ ih (w x)

end QIso.Supplement.ShearRequests

end

/-!
## The same request bound on the internal shear policy
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.ShearRequests
open ShearBill DigitRequests
open Carry Wiring PrimeCuts
universe u v w z
variable {I : Type u} (A : I → Axis.{u}) [Fintype I]
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 12000
set_option maxHeartbeats 1600000
open FlagRun PositionScan
variable {d z L B H c a : ℕ} (b : ExplicitPosition.Budget A a (L*d))
open Tensor.Problem FlagScan
variable (R : SmallMove.Room c L d z) (facts : ClassicalFacts.{u,u,u} c)
    (P : Parameters c d z L B) (cap : L^2 ≤ B)
    (large : 256*(PrimeCuts.allowance B z + 1)^3 < B*d^2)
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 295000
set_option synthInstance.maxSize 16700
open DigitTrace CallCost ShearPlan
set_option maxHeartbeats 6900000
set_option synthInstance.maxHeartbeats 370000
variable (win : Space d z L B (scale L H))

def rate (d z L : ℕ) := 2^(2*L*d^2/z)*2^(39*units (L*d))

theorem fee_bound :
    LayerRequests.Screened (inputs A) (d := d) (z := z) (L := L) (m := 2^(L*d)) (B := B)
      (N := 2^units (L*d)) (guide A b facts P large) (fee A b facts P large win)
      (2^(39*units (L*d))) := by
  let n := AxisPlan.capacity d L 1
  have pos : 0 < n := by unfold n AxisPlan.capacity; omega
  have room : 4*(L*d) ≤ n := by unfold n AxisPlan.capacity; omega
  have w := linear (positive P)
  have x := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 28 w)
  intro K _ _ f inj
  exact LayerRequests.hard (inputs A) P large (MatrixMeet.first_ok A)
    (b.total.trans (Nat.pow_le_pow_right (by decide) (by unfold n AxisPlan.capacity; omega)))
    ((volume_eq A).le.trans b.total) facts (AxisPlan.supply (inputs A) P large pos room)
    ((positive P).trans_le w) le_rfl (Nat.pow_le_pow_right (by decide) w) x
    (fun _ k => fits P win k) f inj

theorem priced_bound (J : Subgroup (Changes A)) :
    DigitRequests.Ready (priced A b R facts P cap large win J) (rate d z L) := by
  letI := Wiring.finite A
  have w := linear (positive P)
  exact LayerRequests.first (inputs A) (rows A) (keys A) R facts.primitive
    ((volume_eq A).le.trans b.total) P (separated A) (soluble A) (ShearPlan.order A b cap)
    (MatrixMeet.first A) (MatrixMeet.first_ok A) b.total J (ShearPlan.hard A b facts P large)
    ((positive P).trans_le w) le_rfl (Nat.pow_le_pow_right (by decide) w)
    (guide A b facts P large) (fee A b facts P large win) (fee_bound A b facts P large win)

end QIso.Supplement.ShearRequests

end

/-!
## Only a completed instruction recovers a shear
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.ShearRequests
open ShearBill DigitRequests

section Tree
open Carry Wiring PrimeCuts
universe u v w z
variable {I : Type u} (A : I → Axis.{u}) [Fintype I]
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 12000
set_option maxHeartbeats 1600000
open FlagRun PositionScan
variable {d z L B H c a : ℕ} (b : ExplicitPosition.Budget A a (L*d))
open Tensor.Problem FlagScan
variable (R : SmallMove.Room c L d z) (facts : ClassicalFacts.{u,u,u} c)
    (P : Parameters c d z L B) (cap : L^2 ≤ B)
    (large : 256*(PrimeCuts.allowance B z + 1)^3 < B*d^2)
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 295000
set_option synthInstance.maxSize 16700
open DigitTrace CallCost ShearPlan
set_option maxHeartbeats 6900000
set_option synthInstance.maxHeartbeats 370000
variable (win : Space d z L B (scale L H))

variable {X : Type u} [MulAction (Changes A) X] [Fintype X] {Z : Type v}
    {f g : X → Z} {s : View A}

theorem instruction_bound (t : FlagRun.Task s f g (bounds A (L*d))) :
    Limited (instruction A b R facts P cap large win t) (rate d z L) := by
  cases t with
  | normalize | again => exact Limited.empty
  | done q v =>
    unfold instruction
    dsimp only
    unfold Limited
    dsimp only [Docket.ofTrace]
    apply terminal_bound
    intro w
    exact priced_bound A b R facts P cap large win w.flags.stabilizer

theorem tree_bound (F : FlagRun.Plan A f g (bounds A (L*d))) (s : View A) :
    Limited (tree A b R facts P cap large win F s) (rate d z L) :=
  traverse_bound _ _ (fun w => instruction_bound A b R facts P cap large win (F w)) _ _

end Tree

section Mask
open Carry Wiring PrimeCuts
universe u v w z
variable {I : Type u} (A : I → Axis.{u}) [Fintype I]
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 12000
set_option maxHeartbeats 1600000
open FlagRun PositionScan
variable {d z L B H c a : ℕ} (b : ExplicitPosition.Budget A a (L*d))
open Tensor.Problem FlagScan
variable (R : SmallMove.Room c L d z) (facts : ClassicalFacts.{u,u,u} c)
    (P : Parameters c d z L B) (cap : L^2 ≤ B)
    (large : 256*(PrimeCuts.allowance B z + 1)^3 < B*d^2)
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 295000
set_option synthInstance.maxSize 16700
open DigitTrace CallCost ShearPlan
set_option maxHeartbeats 6900000
set_option synthInstance.maxHeartbeats 370000
variable (win : Space d z L B (scale L H))

open ExplicitPosition
attribute [local instance] DiagonalAction.onPoints DiagonalAction.enumeration
variable {C : Type u} [Group C] {X : Type u} [MulAction C X] (M : Model C X A a)

theorem mask_bound (S : List C) (f g : X → Option ℕ) :
    Limited (mask A b R facts P cap large win M S f g) (rate d z L) := by
  unfold mask
  apply Limited.reserve
  exact tree_bound _ _ _ _ _ _ _ _ _ _

end Mask

end QIso.Supplement.ShearRequests

end
