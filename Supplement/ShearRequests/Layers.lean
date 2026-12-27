import Supplement.MixedDimension.Layer
import Quasigroup.ShearBillRecover
import Quasigroup.ShearBillPass
import Quasigroup.ShearBillLayer
import Quasigroup.ShearBillSeries
import Quasigroup.ShearBillRoute
import Quasigroup.ShearBillCall

/-!
# The shear series on a surviving board
-/

/-!
## Trace the surviving answer down the shear series
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.ShearRequests
open ShearBill DigitRequests

section Recover
open DigitTrace LiftMeter Shifts Short Glue Schreier
universe u v w z
variable {G : Type u} [Group G] {n m : ℕ} {l : Prices}
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 14500
variable [Finite G] {I D : Type u} [AddCommGroup D] {R : Type} [AddCommGroup R]
    {Z : Type} {K : Type} {B : K → Type} [∀ k, AddCommGroup (B k)]
    {P : Action G I D R} {φ : ∀ k, R →+ B k} {f h : Pattern I R Z}

variable {N : Subgroup G} [N.Normal] (d : P.Layer N) [DecidableEq R] [Finite R] [Fintype K]
    {L : List f.Open} {cap : ℕ} {T : List N} {member : G → List G → Bool}
    (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    (split : Split φ) (gen : groupOf T = ⊤) (all : ∀ i, i ∈ L) (bound : Nat.card R ≤ cap)
    (M : Meter P φ f h n) (read : MeterLog M l)
    (s : State G) (valid : (reply s).Correct (P.Coarse φ f h))

theorem recover_bound {j : ℕ} (w : MeterBound (@read) j) :
    Bound (recover d ok split gen all bound M (@read) s valid).log j := by
  rcases s with _ | ⟨g,U⟩
  · exact DigitRequests.empty
  exact w _

end Recover

section Pass
open DigitTrace LiftMeter Shifts Short Glue Schreier
universe u v w z
variable {G : Type u} [Group G] {n m : ℕ} {l : Prices}
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 14500

variable [Finite G] {N : Subgroup G} (b : Board G) [N.Normal]
    {A : Type u} [AddCommGroup A] [Finite A] [AddAction A b.X]
    [NeZero n] [Module (ZMod n) A] {K : Type} [Fintype K]
    {B : K → Type} [∀ k, AddCommGroup (B k)] [∀ k, Finite (B k)] [∀ k, DecidableEq (B k)]
    {d : Normalizer G A b.X} {φ : ∀ k, ZMod n →+ B k} {e : ℕ}
    (r : d.Represents N) (split : Split φ) (code : Code (ZMod n) (b.Colors → ℤ))
    {member : G → List G → Bool} (ok : ∀ g T, member g T = true ↔ g ∈ groupOf T)
    {T : List N} (gen : groupOf T = ⊤) (cap : ∑ k, Nat.card (B k) ≤ e)

theorem pass_bound (M : Meter (d.rows (ZMod n)) φ (pattern A code b.left) (pattern A code b.right) m)
    (read : MeterLog M l) (s : (b.pass r split code member ok T gen cap).next.Answer)
    {j : ℕ} (w : MeterBound (@read) j) :
    Bound (ShearBill.pass b r split code ok gen cap M (@read) s).log j := by
  unfold ShearBill.pass
  apply recover_bound
  exact w

end Pass

section Layer
open DigitTrace LiftMeter Shifts Short Glue Schreier
universe u v w z
variable {G : Type u} [Group G] {n m : ℕ} {l : Prices}
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 14500
open Adic Board NormalSection
variable [Finite G] {H N : Subgroup G} {e a d M c t : ℕ}
    {member : G → List G → Bool} (pol : Policy G a d M)
    (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S) (room : Nat.card G ≤ 2^a)
    (guide : PricedPolicy pol l)
set_option maxHeartbeats 3900000

theorem layer_bound (x : LayerData H N e) (r : PrimePowers x.m d) (b : Board G) (fix : b.Fixed H)
    (limit : b.degree ≤ M) (s : (x.eliminate member ok b fix).next.Answer)
    {j : ℕ} (w : DigitRequests.Ready guide j) :
    Bound (ShearBill.layer pol ok room guide x r b fix limit s).log j := by
  letI := x.den
  letI := x.num
  letI := x.orders
  letI : ∀ i, NeZero (x.m i) := fun i => ⟨(x.positive i).ne'⟩
  letI := x.abelian.comm
  letI := x.abelian.module
  letI := translate H N (X := b.X) fix
  unfold ShearBill.layer
  apply pass_bound
  intro g S q
  exact DigitRequests.schedule pol ok q _ _ r guide w

end Layer

section Series
open DigitTrace LiftMeter Shifts Short Glue Schreier
universe u v w z
variable {G : Type u} [Group G] {n m : ℕ} {l : Prices}
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 14500
open Adic Board NormalSection
variable [Finite G] {H N : Subgroup G} {e a d M c t : ℕ}
    {member : G → List G → Bool} (pol : Policy G a d M)
    (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S) (room : Nat.card G ≤ 2^a)
    (guide : PricedPolicy pol l)
set_option maxHeartbeats 3900000

open FlagShear

theorem series_bound {j : ℕ} (w : DigitRequests.Ready guide j)
    (p : Series e H N t) (r : Series.Schedule d c p)
    (b : Board G) (fix : b.Fixed H) (limit : extent e b ^ (8^t) ≤ M)
    (s : (p.route member ok b fix).last.Answer) :
    Bound (ShearBill.series pol ok room guide p r b fix limit s).log j := by
  induction p generalizing b with
  | stop => exact DigitRequests.empty
  | step x p ih =>
    rw [ShearBill.series]
    apply Bound.append
    · apply ih
    exact layer_bound _ _ _ _ _ _ _ _ _ _ w

end Series

end QIso.Supplement.ShearRequests

end

/-!
## The subgroup and the actual terminal call
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.ShearRequests
open ShearBill DigitRequests

section Route
open DigitTrace LiftMeter Shifts Short Glue Schreier
universe u v w z
variable {G : Type u} [Group G] {n m : ℕ} {l : Prices}
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 14500

open ShearPlan FlagShear Carry Wiring Adic
variable {H N : Subgroup G} {e t : ℕ} (b : Board G)

theorem moved (e₀ : H = N) (r : Board.Route b N e t) (data : r.need)
    (read : ∀ s : r.last.Answer, Trace s.val (r.restore data s).val m l)
    {j : ℕ} (w : ∀ s, Bound (read s).log j) (s : (move b e₀ r).last.Answer) :
    Bound (moveReplay b e₀ r data read s).log j := by
  subst H
  exact w s

variable {I : Type v} {A : I → Axis.{w}} {ρ : G →* Changes A}
    {h d a M c : ℕ} (F : Filtration A ρ h) [Finite G] (sq : Squarefree n)
    (multiple : ∀ i, (A i).p ∣ n)
    [Fintype I] (B₀ : Board G)
    {J : Type z} {B : J → Axis.{w}} {π : G →* Changes B}
    (onto : Function.Surjective π) (eq : π.ker = F.level 1)
    (pol : Policy G a d M) (small : Nat.card G ≤ 2^a)
    (bound : n ≤ d) (few : n ≤ 2^c)
    (span : extent n B₀ ^ (8^(Nat.clog 2 h)) ≤ M)
    (guide : PricedPolicy pol l)

theorem route_bound {j : ℕ} (w : DigitRequests.Ready guide j)
    (s : (stage F sq multiple B₀ onto eq).route.last.Answer) :
    Bound (ShearBill.route F sq multiple B₀ onto eq pol small bound few span guide s).log j := by
  unfold ShearBill.route
  apply moved
  intro t
  exact series_bound _ _ _ _ w _ _ _ _ _ _

end Route

section Call
open Carry Wiring Shifts FlagRun FlagShear Adic
universe u v w z
variable {I : Type v} {A : I → Axis.{u}} {X : Type (max u v)} {Z : Type z}
    [MulAction (Changes A) X] [Fintype X] [Fintype I]
    {p : Limits} {s : View A} {c e : X → Z} {a d M : ℕ}
set_option maxHeartbeats 1500000
open DigitTrace ShearPlan
variable {l : Prices} (K : Kit A p a d M)
    (price : ∀ s : View A, PricedPolicy (K.policy s) l)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 14500
set_option maxHeartbeats 4200000

theorem terminal_bound {j : ℕ} (w : ∀ s, DigitRequests.Ready (price s) j)
    (q : Call s c e p) (v : q.stage.Direct p.T p.d p.a p.η) :
    Bound (ShearBill.terminal K price q v).log j := by
  unfold ShearBill.terminal
  apply route_bound
  exact w _

end Call

end QIso.Supplement.ShearRequests

end
