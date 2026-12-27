import Supplement.MixedDimension.Layer
import Quasigroup.DigitTraceHop
import Quasigroup.DigitTraceCompile
import Quasigroup.DigitTraceRows
import Quasigroup.DigitTraceReceipt
import Supplement.MixedDimension.Policy

/-!
# The stage receipt, including failed comparisons
-/

/-!
## Silent and nonsilent rows of a reverse plan
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.DigitRequests
open DigitTrace
open LiftMeter CallCost
open VectorChain
open Short Shifts FlagScan Separation VectorModel
universe u

theorem convert_plan {G : Type u} [Group G] {a d e i : ℕ} {m : Prices}
    {A : Stage G} {H : Subgroup G} {F : VectorChain.Frame A H e i}
    {x y : Plan F a} {c : PlanLog x m = PlanLog y m} {u : PlanLog y m}
    (eq : x = y) (p : OnPlan u d) : OnPlan (c.mpr u) d := by
  cases eq
  exact p

variable {G : Type u} [Group G] {H N : Subgroup G} {S : List G}
    {P : Finset ℕ} {d : ℕ} (cap : Cap P d)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 140000
open Subgroup Schreier NormalSection
variable {b : ℕ} {R : List (List G)} [H.Normal] (v : KernelScan.Valid H b R)
    (power : ∀ g ∈ H, g^common P d = 1)
variable [Finite G] {member : G → List G → Bool}
    (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    {cost : ℕ → ℕ} (small : ∀ i, Small ⊤ (derived H i) (cost i))
variable (gen : groupOf S = ⊤)
variable {n : ℕ → ℕ}
    (quot : ∀ i, n i = Nat.card (Q (derived H (i+1)) (derived H i)))
set_option synthInstance.maxSize 8192

variable {z M : ℕ} (pol : Adic.Policy G z d M) (room : Nat.card G ≤ 2^z)

variable {l : Prices} (guide : PricedPolicy pol l)
set_option maxHeartbeats 3060000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 14500

variable {t : ℕ} (keep : Ready guide t)
include keep

theorem hop_bound (i : ℕ) (A : Stage G) (fix : A.board.Fixed (derived H (i+1)))
    (f : (A.board.X → ℕ) → G → Bool) (eq : f = A.equal) (p : A.board.degree ≤ M) :
    OnPlan (hopLog cap v power ok small gen quot pol room guide i A fix f eq p) t := by
  unfold hopLog
  by_cases a : silent A (KernelScan.term R i) = true
  · have hx : instDecidableEqBool (silent A (KernelScan.term R i)) true = isTrue a :=
      Subsingleton.elim _ _
    simp only [dif_pos a,id_eq]
    apply convert_plan
    · simp only [hopPlan,hop,hx,eq_mpr_eq_cast,cast_eq]
    apply OnPlan.change
    exact fun _ => empty
  · have hx : instDecidableEqBool (silent A (KernelScan.term R i)) true = isFalse a :=
      Subsingleton.elim _ _
    simp only [dif_neg a,id_eq]
    apply convert_plan
    · simp only [hopPlan,hop,hx,eq_mpr_eq_cast,cast_eq]
    apply OnPlan.change
    apply OnPlan.copy
    exact layer_bound _ _ _ _ _ _ _ _ _ _ _ _ keep

end QIso.Supplement.DigitRequests

end

/-!
## Reverse composition of all derived stages
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.DigitRequests
open DigitTrace
open LiftMeter CallCost
open VectorChain
open Short Shifts FlagScan Separation VectorModel
universe u
variable {G : Type u} [Group G] {H N : Subgroup G} {S : List G}
    {P : Finset ℕ} {d : ℕ} (cap : Cap P d)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 140000
open Subgroup Schreier NormalSection
variable {b : ℕ} {R : List (List G)} [H.Normal] (v : KernelScan.Valid H b R)
    (power : ∀ g ∈ H, g^common P d = 1)
variable [Finite G] {member : G → List G → Bool}
    (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    {cost : ℕ → ℕ} (small : ∀ i, Small ⊤ (derived H i) (cost i))
variable (gen : groupOf S = ⊤)
variable {n : ℕ → ℕ}
    (quot : ∀ i, n i = Nat.card (Q (derived H (i+1)) (derived H i)))
set_option synthInstance.maxSize 8192

variable {z M : ℕ} (pol : Adic.Policy G z d M) (room : Nat.card G ≤ 2^z)

variable {l : Prices} (guide : PricedPolicy pol l)
set_option maxHeartbeats 3060000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 14500

variable {t : ℕ} (keep : Ready guide t)
include keep

theorem stack_bound (i : ℕ) (A : Stage G) (fix : A.board.Fixed (derived H i))
    (f : (A.board.X → ℕ) → G → Bool) (eq : f = A.equal)
    (limit : A.board.weight (P.card*d) ^ (9^i) ≤ M) :
    OnPlan (stack cap v power ok small gen quot pol room guide i A fix f eq limit) t := by
  induction i generalizing A with
  | zero => exact fun _ => empty
  | succ i ih =>
    unfold stack
    dsimp only
    apply OnPlan.rename
    apply OnPlan.join
    · exact hop_bound _ _ _ _ _ _ _ _ _ _ keep _ _ _ _ _ _
    exact ih _ _ _ _ _

theorem compiled (A : Stage G) (limit : A.board.weight (P.card*d) ^ (9^R.length) ≤ M) :
    OnPlan (compileLog cap v power ok small gen quot pol room guide A limit) t := by
  apply OnPlan.recount
  exact stack_bound _ _ _ _ _ _ _ _ _ _ keep _ _ _ _ _ _

end QIso.Supplement.DigitRequests

end

/-!
## Reassemble the traces of the actual representatives
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.DigitRequests
open DigitTrace
open LiftMeter CallCost
open VectorChain
open Short Shifts FlagScan VectorModel Subgroup Isolation
universe u v
variable {G : Type u} [Group G] [Finite G] {J : Subgroup G}
    {L : List G × List G} {r b t : ℕ}
    {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y] {U : List Y} {m : ℕ}
    (sz : Nat.card Y ≤ m) (base : Sims.Base (⊤ : Subgroup G) U) (pos : 0 < m)
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8192
open Separation
variable {Z : KernelScan.Output G} {p : ℕ}
variable (h : VectorChain.Ready Z b r p) (A : Stage G)
variable (mass : Nat.card G ≤ 2^b) (pol : Adic.Policy Z.cut.J b m (footprint G m p A.board.degree))
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 1700000
open Glue Schreier
variable (s : Terminals sz base pos h A)

variable {l : Prices} (guide : PricedPolicy pol l)
set_option synthInstance.maxSize 13500
set_option maxHeartbeats 2770000
set_option synthInstance.maxHeartbeats 243000

variable (keep : Ready guide t)
include keep

theorem branch_bound (g : G) :
    OnPlan (DigitTrace.branch sz base pos h A mass pol guide g) t := by
  unfold DigitTrace.branch
  apply compiled
  exact keep

theorem batch_bound :
    Bound (DigitTrace.batch sz base pos h A mass pol s guide) t := by
  unfold Bound
  dsimp only [DigitTrace.batch]
  apply flatten
  intro g
  exact branch_bound sz base pos h A mass pol guide keep g (s g)

end QIso.Supplement.DigitRequests

end

/-!
## Requests and matrix work on the original stage receipt
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.DigitRequests
open DigitTrace
open CallCost
open AxisPlan
open TerminalScan VectorChain VectorModel Short Shifts PrimeCuts PositionScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction
open FlagScan Finest SmallMove
universe u v
variable {G : Type u} [Group G] [Finite G] {Y : Type v} [MulAction G Y]
    [DecidableEq Y] [Finite Y] {I : Type u} [Fintype I]
    {d z L B H c : ℕ} {Z : KernelScan.Output G} {U : List Y} {T : Stage G}
    (D : I → Input G) (A : ∀ i, Deck (D i).V) (O : Deck I)
    (r : Room c L d z) (facts : ClassicalFacts.{u,u,u} c)
    (vol : PrimeCuts.volume D ≤ 2^(L*d))
    (distinct : Function.Injective (fun i => (D i).p)) (old : IsSolvable (start D))
    (i : Instance c d z L B H Z U T) (data : i.Data)
    (large : 256*(PrimeCuts.allowance B z + 1)^3 < B*d^2)
set_option maxHeartbeats 3530000
set_option synthInstance.maxHeartbeats 295000
set_option synthInstance.maxSize 15300

set_option maxHeartbeats 4820000
set_option synthInstance.maxHeartbeats 370000

theorem original :
    Bound (DigitTrace.actual D A O r facts vol distinct old i data large)
      (2^(2*L*d^2/z)*2^(39*units (L*d))) := by
  unfold DigitTrace.actual DigitTrace.inspect
  apply Bound.cast
  apply batch_bound
  exact LayerRequests.digit D A O r facts vol distinct old i large

theorem requests :
    let o := AxisPlan.receipt D A O r facts vol distinct old i data large
    let x := DigitTrace.actual D A O r facts vol distinct old i data large
    x.detail.requests ≤ o.digits * 2^(2*L*d^2/z + 39*units (L*d)) ∧
    x.detail.work ≤ o.digits * 2^(2*L*d^2/z + 61*units (L*d)) :=
  (original D A O r facts vol distinct old i data large).totals

end QIso.Supplement.DigitRequests

end
