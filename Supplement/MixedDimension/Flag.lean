import Quasigroup.LayerBillSeries
import Supplement.MixedDimension.Bill
import Quasigroup.LayerBillGather

/-!
# One potential for the entire flag
-/

/-!
## Summing requests over a flag

Keep the potential only on the unprocessed subspace. If a quotient
fails, the existing execution records no request at later layers.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LayerRequests
open Gluing Gluing.Calls Short Glue Schreier Tensor
open CallCost LayerBill MatrixCost MixedDimension
universe u v w r t
set_option maxHeartbeats 1280000
set_option synthInstance.maxHeartbeats 155000
set_option synthInstance.maxSize 10400

variable {G : Type u} [Group G] [Finite G] {M : Type v} [AddCommGroup M]
    [DistribMulAction G M] {A B : G → Prop} {n b c p N : ℕ}

def Small {f : Task G M b} (fee : Detail f c) (a : ℕ) :=
  ∀ (S : List G) (P : Patch (groupOf S) M) (w : M), (fee S P w).requests ≤ a

theorem transported {j k : ℕ} {e : Bill j c = Bill k c} (a : Bill k c) (eq : j = k) :
    (e.mpr a).requests = a.requests := by
  cases eq
  rfl

theorem once (r : Result A n) (f : At A B b)
    (fee : ∀ u S h, Bill (f u S h).2.val c)
    (small : ∀ u S h, (fee u S h).requests ≤ N) :
    (LayerBill.once r f fee).requests ≤ N := by
  rcases r with ⟨_|⟨u,S⟩,ok,sz,t,l,full⟩
  · exact Nat.zero_le _
  exact small u S _

section
variable {D E : AddSubgroup M} (h : InvariantUnder G D) (k : InvariantUnder G E)
    (P : Patch G M) (w : M)
    (f : letI := Section.layerAct h k; Task G (Section.Layer D E) b)
    (r : Record A n b) (prev : ∀ g, A g → P.error g - w ∈ E)

theorem step (start : Bill r.charges.sum c) (fee : letI := Section.layerAct h k; Detail f c)
    (small : letI := Section.layerAct h k; Small fee N) :
    (LayerBill.step h k P w f r prev start fee).requests ≤ start.requests + N := by
  letI := Section.layerAct h k
  unfold LayerBill.step
  rw [transported _ (by simp only [digit,Record.once,List.sum_append])]
  apply Nat.add_le_add_left
  apply once
  intro u S valid
  exact small S _ _

variable [Fact p.Prime] [Finite M]

theorem difference (h : D ≤ E) :
    cost N (dim p (Section.Layer D E)) + cost N (dim p D) ≤ cost N (dim p E) := by
  let eq : D ≃ D.comap E.subtype :=
    ⟨fun x => ⟨⟨x.val,h x.property⟩,x.property⟩,fun y => ⟨y.val.val,y.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  have d : dim p D = dim p (D.comap E.subtype) := congrArg (Nat.log p) (Nat.card_congr eq)
  rw [d]
  exact sub_cost (D.comap E.subtype)

end

variable (F : ℕ → AddSubgroup M) (stable : ∀ j, InvariantUnder G (F j))
    (down : ∀ j, F (j+1) ≤ F j) (top : F 0 = ⊤) {e : ℕ}
    (f : ∀ j, j < e → letI := Section.layerAct (stable (j+1)) (stable j)
      Task G (Section.Layer (F (j+1)) (F j)) b)
    (P : Patch G M) (w : M) (r : Record A n b)
    (start : Bill r.charges.sum c)
    (fee : ∀ j (h : j < e), letI := Section.layerAct (stable (j+1)) (stable j); Detail (f j h) c)
    [Fact p.Prime] [Finite M]
    (small : ∀ j (h : j < e), letI := Section.layerAct (stable (j+1)) (stable j)
      Small (fee j h) (cost N (dim p (Section.Layer (F (j+1)) (F j)))))

include small
theorem remaining (j : ℕ) (hj : j ≤ e) :
    (prefixFee F stable down top f P w r start fee j hj).requests + cost N (dim p (F j)) ≤
      start.requests + cost N (dim p M) := by
  induction j with
  | zero =>
    rw [prefixFee,transported _ (by rw [trace])]
    have eq : dim p (F 0) = dim p M := by rw [top,dim,AddSubgroup.card_top]; rfl
    rw [eq]
  | succ j ih =>
    rw [prefixFee,transported _ (by rw [trace])]
    let y := trace F stable down top f P w r j (Nat.le_of_succ_le hj)
    let z := prefixFee F stable down top f P w r start fee j (Nat.le_of_succ_le hj)
    have h := step (stable (j+1)) (stable j) P w (f j hj) y (fun _ a => a.2)
      z (fee j hj) (small j hj)
    refine (Nat.add_le_add_right h _).trans ?_
    rw [Nat.add_assoc]
    exact (Nat.add_le_add_left (difference (down j)) _).trans (ih (Nat.le_of_succ_le hj))

theorem flag (bot : F e = ⊥) :
    (finish F stable down top f P w r start fee bot).requests ≤
      start.requests + cost N (dim p M) :=
  (Nat.le_add_right _ _).trans (remaining F stable down top f P w r start fee small e le_rfl)

end QIso.Supplement.LayerRequests

end

/-!
## Passing to the subgroup for each representative

Charge the entire flag once per actual representative. Restricting
an acting group leaves dimensions and local request bounds unchanged.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LayerRequests
open Gluing Gluing.Calls Short Glue Schreier Tensor
open CallCost LayerBill MatrixCost MixedDimension
universe u v w r t
set_option maxHeartbeats 1280000
set_option synthInstance.maxHeartbeats 155000
set_option synthInstance.maxSize 10400
open AxisSteps AxisProduct
variable {G : Type u} [Group G] [Finite G] {V : Type v} [AddCommGroup V]
    {b c a p N : ℕ}

theorem transfer (i j : DistribMulAction G V) (e : i = j)
    (f : @Task G _ _ V _ j b) {z : @Detail G _ _ V _ j b f c}
    (h : @Small G _ _ V _ j b c f z a) :
    @Small G _ _ V _ i b c _ (carry i j e f z) a := by
  subst j
  exact h

variable [DistribMulAction G V]

theorem pull (H : Subgroup G) {D E : AddSubgroup V} (k : InvariantUnder G D)
    (l : InvariantUnder G E) (s : InvariantUnder H D) (t : InvariantUnder H E)
    (f : letI := Section.layerAct k l; Task G (Section.Layer D E) b)
    {z : letI := Section.layerAct k l; Detail f c}
    (h : letI := Section.layerAct k l; Small z a) :
    letI := Section.layerAct s t
    Small (downFee H k l s t f z) a := by
  letI := Section.layerAct k l
  apply transfer _ _ (AxisSteps.natural H k l s t) (restrictTo H f)
  exact fun S P w => h _ (AxisSteps.relay H S P) w

variable [Finite V] {A : Subgroup G}
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    (C : Chain G (⊤ : AddSubgroup V)) (s : LayerTasks A V b)
    (S : List A) (P : Patch (groupOf S) V) (x : V)
    (fee : ∀ {W : Type v} [AddCommGroup W] [DistribMulAction G W] [Finite W],
      ∀ (q : Section G V W) (irr : Simple G W), Detail (s q irr) c)
    (small : ∀ {W : Type v} [AddCommGroup W] [DistribMulAction G W] [Finite W],
      ∀ (q : Section G V W) (irr : Simple G W), Small (fee q irr) (cost N (dim p W)))

include small

theorem interval (j : ℕ) (e : j < C.length) :
    let l : InvariantUnder A (C.F (j+1)) := fun a => C.stable _ a.val
    let r : InvariantUnder A (C.F j) := fun a => C.stable _ a.val
    letI := Section.layerAct l r
    Small (intervalFee C (@s) (@fee) j e)
      (cost N (dim p (Section.Layer (C.F (j+1)) (C.F j)))) := by
  letI := Section.layerAct (C.stable (j+1)) (C.stable j)
  let u : InvariantUnder A (C.F (j+1)) := fun a => C.stable _ a.val
  let v : InvariantUnder A (C.F j) := fun a => C.stable _ a.val
  exact transfer _ _ (AxisSteps.natural A (C.stable (j+1)) (C.stable j) u v)
    _ (small (Section.layer _ _) (C.simple_at j e))

theorem lower (j : ℕ) (e : j < C.length) :
    let h : ∀ i, InvariantUnder (groupOf S) (C.F i) := fun i a => C.stable i a.val.val
    letI := Section.layerAct (h (j+1)) (h j)
    Small (lowerFee C (@s) S (@fee) j e)
      (cost N (dim p (Section.Layer (C.F (j+1)) (C.F j)))) := by
  let l : ∀ i, InvariantUnder A (C.F i) := fun i a => C.stable i a.val
  let h : ∀ i, InvariantUnder (groupOf S) (C.F i) := fun i a => l i a.val
  exact pull (groupOf S) (l _) (l _) (h _) (h _) (CallCost.interval C (@s) j e)
    (interval C (@s) (@fee) (@small) j e)

variable [Fact p.Prime]

theorem one :
    (branchFee ok C (@s) S P x (@fee)).requests ≤ cost N (dim p V) := by
  let h : ∀ i, InvariantUnder (groupOf S) (C.F i) := fun i a => C.stable i a.val.val
  let z := Calls.initial (Sims.member_subtype (Sims.member_subtype ok A) (groupOf S))
    (internal S) (internal_all S)
  have t := flag C.F h C.down C.top (CallCost.lower C (@s) S) P x (Record.start z b)
    (Bill.empty _ c) (lowerFee C (@s) S (@fee)) (lower C (@s) S (@fee) (@small)) C.bot
  exact t.trans (Nat.zero_add _).le

variable {q : ℕ} {J : Subgroup G} (U : Split A J q) (P' : Patch J V) (w : V)

theorem total (L : List J) :
    (accumulate ok C (@s) U P' w (@fee) L).requests ≤ L.length * cost N (dim p V) := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons t L ih =>
    rw [accumulate,List.length_cons,Nat.succ_mul,Nat.add_comm]
    rw [transported _ (by rw [List.flatMap_cons,List.sum_append])]
    rw [transported _ (by rw [List.sum_append])]
    exact Nat.add_le_add (one ok C (@s) U.keys (U.restricted P') (P'.reset t w) (@fee) (@small)) ih

theorem reps :
    (combine ok C (@s) U P' w (@fee)).requests ≤ q * cost N (dim p V) :=
  (total ok C (@s) (@fee) (@small) U P' w U.reps).trans (Nat.mul_le_mul_right _ U.few)

end QIso.Supplement.LayerRequests

end
