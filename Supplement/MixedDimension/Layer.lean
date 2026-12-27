import Supplement.MixedDimension.Log
import Quasigroup.DigitTraceTransport
import Supplement.MixedDimension.Primary
import Quasigroup.DigitTraceMeasured
import Quasigroup.DigitTracePlan
import Quasigroup.DigitTraceLayer

/-!
# The recorded lift on a vector layer
-/

/-!
## Transport the same estimate across residue coordinates
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.DigitRequests
open DigitTrace LayerRequests
open LiftMeter CallCost
open Short Shifts Schreier VectorModel
universe u v w r t l
variable {G : Type u} [Group G] {n a m : ℕ} {b : Prices}
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 170000
open Glue
variable [Finite G] {I : Type u} {D : Type u} [AddCommGroup D] {R : Type} [AddCommGroup R]
    {Z : Type} {K : Type} {B : K → Type} [∀ k, AddCommGroup (B k)]
    {P : Action G I D R} {φ : ∀ k, R →+ B k} {f h : Pattern I R Z}

variable {j : ℕ}

def MeterBound {M : Meter P φ f h n} (r : MeterLog M b) (j : ℕ) :=
  ∀ {g : G} {S : List G} (q : P.CoarseAnswer φ f h g S), Bound (r q) j

theorem residues {ψ : ∀ k, R →+ B k} (e : φ = ψ) (M : Meter P ψ f h n)
    (r : MeterLog M b) (keep : MeterBound (@r) j) :
    MeterBound (move e M (@r)) j := by
  subst ψ
  exact keep

theorem on_state {M : Meter P φ f h n} (read : MeterLog M b) (keep : MeterBound (@read) j)
    (s : State G) (hs : (reply s).Correct (P.Coarse φ f h)) :
    Bound (steps (@read) s hs) j := by
  rcases s with _ | ⟨g,S⟩
  · exact empty
  exact keep _

end QIso.Supplement.DigitRequests

end

/-!
## One bound for the coarse vector comparison
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.DigitRequests
open DigitTrace LayerRequests
open VectorModel CallCost
open Shifts Short FlagScan Separation
universe u
variable {G : Type u} [Group G] [Finite G] {X : Type u} [MulAction G X]
    [DecidableEq X] [Fintype X] {S : List G} {B : Deck X}
    {K : Type} [Fintype K] {m : K → ℕ} [∀ k, NeZero (m k)] [NeZero (∏ k, m k)]
    (c : Certified (∏ k, m k) B S) (f h : X → ℕ)
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    {a d M : ℕ} (pol : Adic.Policy G a d M)
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 160000

open LiftMeter

variable (cop : Pairwise fun i j => (m i).Coprime (m j))
    (room : Nat.card G ≤ 2^a) (limit : Nat.card X ≤ M) (r : Adic.PrimePowers m d)
    {l : Prices} (guide : PricedPolicy pol l)
set_option maxHeartbeats 2490000
set_option synthInstance.maxHeartbeats 229000
set_option synthInstance.maxSize 12000

theorem measured_bound {t : ℕ} (keep : Ready guide t) :
    MeterBound (measuredLog c f h ok pol cop room limit r guide) t := by
  letI := finite (PhaseScan.positions (∏ k, m k) B S)
  unfold measuredLog
  apply residues
  intro u L q
  exact schedule pol ok q _ _ r guide keep

end QIso.Supplement.DigitRequests

end

/-!
## Plan composition in reverse order
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.DigitRequests
open DigitTrace LayerRequests
open LiftMeter
open Short Shifts Schreier VectorModel
universe u v w r t l
variable {G : Type u} [Group G] {n b a : ℕ} {m : Prices}
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 170000
open VectorChain
variable {A : Stage G} {H N : Subgroup G} {e i j : ℕ}
    {F : VectorChain.Frame A H e i} {R : VectorChain.Frame F.last N e j}

def OnPlan {L : Plan F a} (u : PlanLog L m) (d : ℕ) := ∀ s, Bound (u s) d

namespace OnPlan
variable {d : ℕ} {L : Plan F a} {K : Plan R b} {u : PlanLog L m} {v : PlanLog K m}

theorem join (p : OnPlan u d) (q : OnPlan v d) : OnPlan (u.join v) d :=
  fun s => (q s).append (p _)

theorem recount (p : OnPlan u d) (le : a ≤ n) : OnPlan (u.recount le) d :=
  p

theorem copy (p : OnPlan u d) (C : IndexBoard.Copy F.last H) : OnPlan (u.copy C) d :=
  fun _ => p _

theorem change {F' : VectorChain.Frame A H e i} (eq : F = F') (L : Plan F' a)
    (u : PlanLog L m) (p : OnPlan u d) : OnPlan (PlanLog.change eq L u) d := by
  subst F'
  exact p

theorem rename {t : ℕ} (eq : t = a) (p : OnPlan u d) :
    OnPlan (PlanLog.rename eq u) d := by
  subst t
  exact p

end OnPlan

end QIso.Supplement.DigitRequests

end

/-!
## The vector layer uses the subgroup selected by the coarse solver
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
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000
open Glue Schreier NormalSection
variable [Finite G] [H.Normal] [N.Normal] {m : ℕ}
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    (A : Stage G) (q : ℕ) (a : Abelian H N (LayerModuli.period P d q)) (gen : groupOf S = N)
    (fix : A.board.Fixed H) (small : Small ⊤ N m)
set_option synthInstance.maxSize 8192

variable {z M : ℕ} {l : Prices} (pol : Adic.Policy G z d M)
    (room : Nat.card G ≤ 2^z) (limit : A.board.degree ≤ M) (guide : PricedPolicy pol l)
set_option maxHeartbeats 3020000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 14300

theorem layer_bound {b : ℕ} (keep : Ready guide b) :
    OnPlan (atLayer cap ok A q a gen fix small pol room limit guide) b := by
  letI := A.order.dec
  letI := units cap q
  letI := order cap q
  letI : (groupOf S).Normal := gen.symm ▸ (inferInstance : N.Normal)
  intro s
  unfold atLayer
  apply Bound.cast
  apply on_state
  exact measured_bound _ _ _ _ _ _ _ _ _ _ keep

end QIso.Supplement.DigitRequests

end
