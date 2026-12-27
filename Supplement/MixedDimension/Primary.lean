import Supplement.MixedDimension.Log
import Quasigroup.DigitTraceZero
import Quasigroup.DigitTraceEach
import Quasigroup.DigitTracePrimary
import Quasigroup.DigitTraceSchedule

/-!
# Primary comparisons with zero exponents
-/

/-!
## One call per executed primary layer
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.DigitRequests
open DigitTrace LayerRequests
open CallCost Gluing Gluing.Calls Tensor Adic
universe u
variable {G : Type u} [Group G] [Finite G] {I : Type u}
    {R : Type} {Y : Type u} [AddCommGroup R] [AddCommGroup Y] [DistribMulAction G Y] [Finite Y]
    {n a p e : ℕ} {b : Prices} {σ : G →* Equiv.Perm I}
    (S : letI := perm σ R; Section G (I → R) Y)
    (f : ℤ →+ R) (onto : Function.Surjective f)
    (kill : ∀ x : R, p^e • x = 0)
    (q : Adic.Prepared σ p a) (cost : Priced q b)
    (pass : ∀ s ∈ q.tests, wordAct Y s [0,1,2] = 0)
    (P : Patch G Y) (y : Y) {A : G → Prop} (x : Result A n) (r : Log x.calls b)
set_option maxHeartbeats 2320000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 12500

variable {l : ℕ}

theorem powers (old : Bound r l) (small : Within cost.detail l) :
    Bound (DigitTrace.powered S f onto kill q cost pass P y x r) l := by
  letI := perm σ R
  letI := perm σ (ZMod p)
  unfold DigitTrace.powered
  apply Bound.cast
  unfold Bound
  dsimp only [Log.take]
  apply series
  · exact old
  intro j hj
  letI := Adic.layerAct S p j
  exact small (Adic.source σ f onto p j S) (fun s m => inherits S p j (pass s m))

theorem zeros (avail : 0 < e → Priced q b) (old : Bound r l)
    (small : ∀ h, Within (avail h).detail l) :
    Bound (withZero S f onto kill q pass P y x r avail) l := by
  cases e with
  | zero => exact old
  | succ e => exact powers S f onto kill q _ pass P y x r old (small (Nat.succ_pos e))

end QIso.Supplement.DigitRequests

end

/-!
## Successive comparisons inherit the earlier log
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.DigitRequests
open DigitTrace LayerRequests
open CallCost
open Gluing Gluing.Calls Short Glue Schreier Tensor
universe u v w
variable {G : Type u} [Group G] [Finite G] {M : Type v} [AddCommGroup M]
    [DistribMulAction G M] {A B : G → Prop} {n c : ℕ} {b : Prices}
set_option maxHeartbeats 1400000

variable {K : Type w} (q : K → G → Prop) (e : K → ℕ)
    (apply : ∀ k, ∀ {H : G → Prop} {l : ℕ}, Result H l →
      Result (fun g => H g ∧ q k g) (l+e k))
    (cost : ∀ k, ∀ {H : G → Prop} {l : ℕ} (x : Result H l),
      Log x.calls b → Log (apply k x).calls b)

variable {t : ℕ}
    (keep : ∀ k, ∀ {H : G → Prop} {l : ℕ} (x : Result H l)
      (w : Log x.calls b), Bound w t → Bound (cost k x w) t)

include keep

theorem successive {H : G → Prop} {n : ℕ} (d : Result H n) (r : Log d.calls b)
    (old : Bound r t) (L : List K) :
    Bound (DigitTrace.each q e (@apply) (@cost) d r L) t := by
  induction L generalizing n H with
  | nil => exact old
  | cons k L ih =>
    rw [DigitTrace.each]
    exact ih _ _ (keep k d r old)

theorem collected (z : Result (fun _ : G => True) 0) (L : List K) (full : ∀ k, k ∈ L) :
    Bound (DigitTrace.collect q e (@apply) (@cost) z L full) t :=
  successive q e (@apply) (@cost) (@keep) z _ (empty.cast _) L

end QIso.Supplement.DigitRequests

end

/-!
## The actual primary schedule
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.DigitRequests
open DigitTrace LayerRequests
open CallCost Gluing Gluing.Calls Short Shifts Schreier Glue
universe u v w
variable {G : Type u} [Group G] {A : Type u} [AddCommGroup A]
    {I : Type u} {R : Type v} [AddCommGroup R] {Z : Type w}
    {P : Action G I A R} {K : Type} {B : K → Type} [∀ k, AddCommGroup (B k)]
    {φ : ∀ k, R →+ B k} {b c : Pattern I R Z} {u : G} {S : List G}
    (h : P.CoarseAnswer φ b c u S) [Finite I] [∀ k, Finite (B k)]
    [Finite G] [Finite A] {a : ℕ} (size : Nat.card A ≤ 2^a)
    {p e : K → ℕ} [∀ k, Fact (p k).Prime]
    (f : ∀ k, ℤ →+ B k) (onto : ∀ k, Function.Surjective (f k))
    (kill : ∀ k, ∀ x : B k, p k ^ e k • x = 0)
    (q : ∀ k, Adic.Prepared (h.piece k).perm (p k) a)
    {r : Prices} (avail : ∀ k, 0 < e k → Priced (q k) r)
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 205000
set_option synthInstance.maxSize 11100

variable {t : ℕ} (small : ∀ k nz, Within (avail k nz).detail t)
include small

theorem one_primary (k : K) {H : groupOf S → Prop} {n : ℕ}
    (d : Result H n) (s : Log d.calls r) (old : Bound s t) :
    Bound (primary h size f onto kill q avail k d s) t := by
  letI := Adic.perm (h.piece k).perm (B k)
  letI := (h.piece k).linearAction
  letI := (h.down k).act
  unfold primary
  exact zeros _ _ _ _ _ _ _ _ _ _ _ old (small k)

variable (D : List K) (full : ∀ k, k ∈ D)
    {member : G → List G → Bool} (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)

theorem primary_list :
    Bound (DigitTrace.all h size f onto kill q avail D full ok) t := by
  unfold DigitTrace.all
  apply collected
  intro k H n d s old
  exact one_primary h size f onto kill q avail small k d s old

end QIso.Supplement.DigitRequests

end

/-!
## A prime outside the range can have no scheduled digit
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.DigitRequests
open DigitTrace LayerRequests
open Shifts CallCost
open Short Schreier Glue Adic
universe u
variable {G : Type u} [Group G] [Finite G] {H N : Subgroup G}
    {I A : Type u} [Finite I] [AddCommGroup A] [Finite A]
    {K : Type} [Fintype K] {m : K → ℕ} [∀ k, NeZero (m k)] {Z : Type}
    {P : Action G I A (ZMod (∏ k, m k))} {c b : Pattern I (ZMod (∏ k, m k)) Z}
    {cop : Pairwise fun i j => (m i).Coprime (m j)}
    {a d M e : ℕ} {member : G → List G → Bool}
    (pol : Policy G a d M) (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)

variable {u : G} {S : List G} (h : P.CoarseAnswer (CRT.read m cop) b c u S)
    (size : Nat.card A ≤ 2^a) (small : Nat.card I ≤ M) (r : PrimePowers m d)

variable {l : Prices} (guide : PricedPolicy pol l)
set_option maxHeartbeats 2310000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 12500

variable {t : ℕ}

omit [Finite I] in
theorem transfer {p : ℕ} {τ : G →* Equiv.Perm I} {x y : Prepared τ p a}
    {e : Priced x l = Priced y l} {v : Priced y l}
    (eq : x = y) (h : Within v.detail t) :
    Within (e.mpr v).detail t := by
  cases eq
  exact h

theorem schedule (keep : Ready guide t) :
    Bound (scheduled pol ok h size small r guide) t := by
  letI := r.prime
  have reduced : Nat.card b.Open ≤ M :=
    (Nat.card_le_card_of_injective _ Subtype.val_injective).trans small
  unfold scheduled
  apply primary_list
  intro k nz
  have pos : r.p k ≤ d := le_of_not_gt fun g => nz.ne' (r.zero k g)
  apply DigitRequests.transfer
  · simp only [Adic.prepare,dif_pos pos]
  · simp only [Adic.prepare,dif_pos pos]
  exact @keep S b.Open inferInstance reduced (h.piece k).perm (r.p k) inferInstance pos

end QIso.Supplement.DigitRequests

end
