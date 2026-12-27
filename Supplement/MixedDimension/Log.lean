import Supplement.MixedDimension.Flag
import Quasigroup.LayerBillSeries
import Quasigroup.DigitTraceLog
import Supplement.MixedDimension.Screen

/-!
# Counting only executed digits
-/

/-!
## Count only executed digits of a filtration
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.DigitRequests
open DigitTrace LayerRequests LayerBill
open CallCost MatrixCost
open Gluing Gluing.Calls Short Glue Schreier Tensor
universe u v w
variable {G : Type u} [Group G] [Finite G] {M : Type v} [AddCommGroup M]
    [DistribMulAction G M] {A B : G → Prop} {n b c : ℕ}
set_option maxHeartbeats 1830000

variable {l : ℕ}

theorem on_call (r : Result A n) (f : At A B b)
    (fee : ∀ u S h, Bill (f u S h).2.val c)
    (small : ∀ u S h, (fee u S h).requests ≤ l) :
    (LayerBill.once r f fee).requests ≤ (CallCost.bill r f).length*l := by
  rcases r with ⟨_|⟨u,S⟩,ok,sz,t,len,full⟩
  · exact Nat.zero_le _
  exact (small u S _).trans_eq (Nat.one_mul _).symm

section
variable {D E : AddSubgroup M} (h : InvariantUnder G D) (k : InvariantUnder G E)
    (P : Patch G M) (w : M)
    (f : letI := Section.layerAct h k; Task G (Section.Layer D E) b)
    (r : Record A n b) (prev : ∀ g, A g → P.error g - w ∈ E)

theorem advance (start : Bill r.charges.sum c) (fee : letI := Section.layerAct h k; Detail f c)
    (old : start.requests ≤ r.charges.length*l)
    (small : letI := Section.layerAct h k; Small fee l) :
    (LayerBill.step h k P w f r prev start fee).requests ≤
      (CallCost.digit h k P w f r prev).charges.length*l := by
  letI := Section.layerAct h k
  unfold LayerBill.step
  rw [transported _ (by simp only [CallCost.digit,Record.once,List.sum_append])]
  simp only [CallCost.digit,Record.once,List.length_append,Nat.add_mul]
  refine Nat.add_le_add old ?_
  apply on_call
  intro u S valid
  exact small S _ _

end

variable (F : ℕ → AddSubgroup M) (stable : ∀ j, InvariantUnder G (F j))
    (down : ∀ j, F (j+1) ≤ F j) (top : F 0 = ⊤) {e : ℕ}
    (f : ∀ j, j < e → letI := Section.layerAct (stable (j+1)) (stable j)
      Task G (Section.Layer (F (j+1)) (F j)) b)
    (P : Patch G M) (w : M) (r : Record A n b)

variable (start : Bill r.charges.sum c)
    (fee : ∀ j (h : j < e), letI := Section.layerAct (stable (j+1)) (stable j); Detail (f j h) c)
    (old : start.requests ≤ r.charges.length*l)
    (small : ∀ j (h : j < e), letI := Section.layerAct (stable (j+1)) (stable j)
      Small (fee j h) l)

include old small

theorem prefix_bound (j : ℕ) (hj : j ≤ e) :
    (prefixFee F stable down top f P w r start fee j hj).requests ≤
      (trace F stable down top f P w r j hj).charges.length*l := by
  induction j with
  | zero =>
    rw [prefixFee,transported _ (by rw [trace]),trace]
    exact old
  | succ j ih =>
    rw [prefixFee,transported _ (by rw [trace]),trace]
    exact advance (stable (j+1)) (stable j) P w (f j hj) _ (fun _ a => a.2)
      _ (fee j hj) (ih (Nat.le_of_succ_le hj)) (small j hj)

theorem series (bot : F e = ⊥) :
    (finish F stable down top f P w r start fee bot).requests ≤
      (CallCost.run F stable down top f P w r bot).charges.length*l :=
  prefix_bound F stable down top f P w r start fee old small e le_rfl

end QIso.Supplement.DigitRequests

end

/-!
## Passing a bound through the unchanged digit log

The denominator is the length of the list of charges. It agrees
with the count returned by the underlying comparison, including
calls that reject their input.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.DigitRequests
open DigitTrace LayerRequests MatrixCost
universe u v
variable {n m l : ℕ} {b : Prices}

def Bound (x : Log n b) (l : ℕ) :=
  x.detail.requests ≤ x.fees.length*l

theorem Bound.calls {x : Log n b} (small : Bound x l) :
    x.detail.requests ≤ n*l :=
  Nat.le_trans small (Nat.le_of_eq (congrArg (· * l) x.length))

theorem Bound.totals {k j i : ℕ} {x : Log n ⟨k,2^(22*j)⟩}
    (small : Bound x (2^i*2^(39*j))) :
    x.detail.requests ≤ n*2^(i+39*j) ∧ x.detail.work ≤ n*2^(i+61*j) := by
  have h := small.calls
  rw [←pow_add] at h
  refine ⟨h,x.detail.limit.trans ((Nat.mul_le_mul_left _ h).trans_eq ?_)⟩
  change 2^(22*j)*(n*2^(i+39*j)) = _
  rw [Nat.mul_left_comm,←pow_add]
  congr 2
  omega

theorem empty : Bound (Log.empty b) l := Nat.zero_le _

theorem Bound.cast {x : Log n b} (h : Bound x l) (e : n = m) : Bound (x.cast e) l := h

theorem Bound.append {x : Log n b} {y : Log m b} (h : Bound x l) (k : Bound y l) :
    Bound (x.append y) l := by
  unfold Bound Log.append
  rw [transported _ (List.sum_append),List.length_append,Nat.add_mul]
  exact Nat.add_le_add h k

theorem flatten {I : Type v} (L : List I) (f : I → List ℕ) {k : ℕ}
    (g : ∀ i, Bill (f i).sum k) (h : ∀ i, (g i).requests ≤ (f i).length*l) :
    (flatBill L f g).requests ≤ (L.flatMap f).length*l := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons i L ih =>
    rw [flatBill,transported _ (by rw [List.flatMap_cons]),transported _ List.sum_append]
    rw [List.flatMap_cons,List.length_append,Nat.add_mul]
    exact Nat.add_le_add (h i) ih

section
variable {G : Type u} [Group G] [Finite G] {a m N : ℕ}

def Ready {pol : Adic.Policy G a m N} (g : PricedPolicy pol b) (l : ℕ) :=
  ∀ (L : List G) {X : Type u} [Finite X] (le : Nat.card X ≤ N)
    (τ : Short.groupOf L →* Equiv.Perm X) (p : ℕ) [Fact p.Prime] (small : p ≤ m),
    Within (g L le τ p small).detail l

end

end QIso.Supplement.DigitRequests

end
