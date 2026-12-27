import Supplement.MixedDimension.Screen
import Quasigroup.LayerBillHard
import Quasigroup.LayerBillPolicy
import Quasigroup.LayerBillInstance

/-!
# The prime policy and the first index
-/

/-!
## Screening a nonsoluble action

A row matched to the digit yields the strong prime estimate.
If none is matched, no nonsoluble branch can be visited.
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

section
open Adic
variable {G : Type u} [Group G] [Finite G] {I : Type u}
    {p a b c l : ℕ} {σ : G →* Equiv.Perm I}

theorem transported_plan {q r : Prepared σ p a} (eq : q = r)
    (g : Guide r b) (fee : Read g c) (h : Within (@fee) l)
    {V : Type u} [AddCommGroup V] [DistribMulAction G V] [Finite V]
    (R : letI := perm σ (ZMod p); Section G (I → ZMod p) V)
    (pass : ∀ s ∈ q.tests, wordAct V s [0,1,2] = 0) :
    letI := perm σ (ZMod p)
    Small (transportPlan eq g fee R pass) l := by
  subst r
  exact h R pass

end

open AxisProduct
open SliceLift
open Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
open FlagScan Finest SmallMove PrimeCuts Isolation QuotientScan
variable {G : Type u} [Group G] {I : Type u} [Fintype I] {D : I → Input G}
    {c d z L B m N : ℕ} {Z : QuotientScan.Result G}
    {E : ∀ i, (D i).Answer (rankCut d z)}

variable (D : I → Input G) (P : Parameters c d z L B)
    (large : 256*(allowance B z + 1)^3 < B*d^2)
    {r n : ℕ}

variable {Y : Type w} [MulAction G Y] [Finite Y] {U : List Y}
    (base : Sims.Base (⊤ : Subgroup G) U) (pts : Nat.card Y ≤ 2^r)
    (vol : PrimeCuts.volume D ≤ 2^(L*d)) (facts : ClassicalFacts.{u,u,u} c)
    (supply : Supply (L := L) D large r n)

variable {j : ℕ} (pos : 0 < j) (size : N ≤ 2^j) (hp : m ≤ 2^j) (index : n ≤ 2^(28*j))

set_option maxHeartbeats 6460000
set_option synthInstance.maxHeartbeats 392000
set_option synthInstance.maxSize 15200

def Screened {h : ResidualScan.Hard D d z L m (B*d^2) N} {b : ℕ}
    (g : HardGuide D (d := d) (z := z) (L := L) (m := m) (B := B) (N := N) h b) {c : ℕ}
    (fee : ReadHard D (d := d) (z := z) (L := L) (m := m) (B := B) (N := N) g c)
    (l : ℕ) :=
  ∀ {K : Type u} [Group K] [Finite K] (f : K →* G) (inj : Function.Injective f)
    (Z : QuotientScan.Result K) (w : ResidualScan.Separated (ResidualScan.restrict D f) Z d z L)
    (member : Z.J → List Z.J → Bool) (ok : ∀ g T, member g T = true ↔ g ∈ groupOf T)
    (cap : Nat.card Z.J ≤ 2^(B*d^2)) {X : Type u} [Finite X] (le : Nat.card X ≤ N)
    (τ : Z.J →* Equiv.Perm X) (p : ℕ) [Fact p.Prime] (small : p ≤ m)
    (ns : ¬IsSolvable τ.range), Within (fee f inj Z w member ok cap le τ p small ns) l

theorem hard (space : ∀ p, p ≤ 2^(L*z) → MatrixCost.Room p r j) :
    Screened D (d := d) (z := z) (L := L) (m := m) (B := B) (N := N)
      (byProgram D P large base pts vol facts supply pos size hp index)
      (LayerBill.hard D P large base pts vol facts supply pos size hp index space) (2^(39*j)) := by
  intro K _ _ f inj Z w member ok cap X _ bound τ p _ small ns
  letI := Adic.perm τ (ZMod p)
  intro V _ _ _ R pass
  let E := w.alignment.rowsAt
  let e := w.alignment.iso
  letI := aligned_soluble e w
  have h := chart e P cap
  dsimp only [LayerBill.hard]
  by_cases hit : ∃ i, primeAt (ResidualScan.restrict D f) w.alignment.rowsAt i = p
  · have k : p ≤ 2^(L*z) := by
      obtain ⟨i,rfl⟩ := hit
      exact prime_width P (D := ResidualScan.restrict D f) vol E i
    let y := supply f E vol (rows_le P (D := ResidualScan.restrict D f) vol E)
      (SliceLift.aligned e) h (CutRouter.present e ok) (CutRouter.model e ok) p k hit
    let T := inheritTrack base pts (f.comp Z.J.subtype)
      (inj.comp Z.J.subtype_injective) p
    rw [dif_pos hit]
    dsimp only [id]
    apply reindex
    · simp only [byProgram,id_eq,dif_pos hit]
    apply transported_plan
    exact design y.1 large y.2 facts T τ bound ok pos size (small.trans hp) index (space p k)
  rw [dif_neg hit]
  dsimp only [id]
  apply reindex
  · simp only [byProgram,id_eq,dif_neg hit]
  apply transported_plan
  exact missing large τ bound ok pos size (small.trans hp) h (fun i g => hit ⟨i,g.symm⟩)

end QIso.Supplement.LayerRequests

end

/-!
## The first cut of an arbitrary digit

The group and membership tests are those refreshed on the
current list of generators. The outer index occurs exactly once.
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
open ResidualScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
open FlagScan Finest SmallMove PrimeCuts
variable {G J : Type u} [Group G] [Group J] {I : Type u}
    (D : I → Input G) (f : J →* G)

open Isolation QuotientScan
variable {c d z L B M : ℕ} [Finite G] [Fintype I]

variable (A : ∀ i, Deck (D i).V) (O : Deck I)
    (r : Room c L d z) (law : PrimitiveInput.{u} c)
    (mass : PrimeCuts.volume D ≤ 2^(L*d))
    (P : Parameters c d z L B)
    (distinct : Function.Injective (fun i => (D i).p))
    (old : IsSolvable (start D)) (size : Nat.card G ≤ 2^(B*d^2))
variable {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y] (U : List Y)
    {m : ℕ} (base : Sims.Base (⊤ : Subgroup G) U) (deg : Nat.card Y ≤ m)
variable (H : Subgroup G) (S : List H)

variable {N : ℕ}
variable (h : Hard D d z L m (B*d^2) N)

variable {j : ℕ} (pos : 0 < j) (room : N ≤ 2^j) (hp : m ≤ 2^j)
    (recall : HardGuide D (d := d) (z := z) (L := L) (m := m) (B := B) (N := N) h (2^(112*j)))

variable (fee : ReadHard D (d := d) (z := z) (L := L) (m := m) (B := B) (N := N)
    (@recall) (2^(22*j)))
    (bound : Screened D (d := d) (z := z) (L := L) (m := m) (B := B) (N := N)
      (@recall) (@fee) (2^(39*j)))
set_option maxHeartbeats 6410000
set_option synthInstance.maxHeartbeats 342000
set_option synthInstance.maxSize 15600

include bound

omit [Fintype I] in
theorem local_bound {K : Type u} [Group K] [Finite K] (f : K →* G) (inj : Function.Injective f)
    (Z : QuotientScan.Result K) (w : Separated (ResidualScan.restrict D f) Z d z L)
    {member : Z.J → List Z.J → Bool} (good : ∀ g T, member g T = true ↔ g ∈ groupOf T)
    {X : Type u} [Finite X] (O : Deck X) (le : Nat.card X ≤ N)
    (τ : Z.J →* Equiv.Perm X) (p : ℕ) [Fact p.Prime] (small : p ≤ m) :
    Within (localFee D size h pos room hp (@recall) (@fee) f inj Z w good O le τ p small)
      (2^(39*j)) := by
  have cap := (Nat.card_le_card_of_injective _ Z.J.subtype_injective).trans
    ((ResidualScan.degree _ inj).trans size)
  letI := Adic.perm τ (ZMod p)
  intro V _ _ _ R pass
  dsimp only [localFee]
  by_cases s : IsSolvable τ.range
  · rw [dif_pos s]
    dsimp only [id]
    apply reindex
    · simp only [localGuide,id_eq,dif_pos s]
    apply transported_plan
    exact all_quiet good pos room (small.trans hp) le s
  rw [dif_neg s]
  dsimp only [id]
  apply reindex
  · simp only [localGuide,id_eq,dif_neg s]
  apply transported_plan
  exact bound f inj Z w member good cap le τ p small s

def Global {K : Type u} [Group K] [Finite K] {a m N k v : ℕ}
    {pol : Adic.Policy K a m N} {g : PolicyGuide pol k} (z : PerDigit g v) (l : ℕ) :=
  ∀ (L : List K) {X : Type u} [Finite X] (le : Nat.card X ≤ N)
    (τ : groupOf L →* Equiv.Perm X) (p : ℕ) [Fact p.Prime] (small : p ≤ m),
    Within (z L le τ p small) l

theorem first :
    Global (policyFee D A O r law mass P distinct old size U base deg H h pos room hp
      (@recall) (@fee)) (2^(2*L*d^2/z)*2^(39*j)) := by
  intro L₀ X _ le τ p _ small
  let Z := refresh D A O r law mass U base deg H L₀
  have w := fresh D A O r law mass P distinct old size U base deg H L₀
  have ok := Sims.decides deg (VectorChain.cutBase (VectorChain.cutBase base H) (groupOf L₀))
  unfold policyFee
  apply lift
  letI := Adic.perm (τ.comp Z.J.subtype) (ZMod p)
  intro V _ act _ R pass
  letI : DistribMulAction Z.J V := act
  exact local_bound D size h pos room hp (@recall) (@fee) (@bound)
    (ResidualScan.inclusion H L₀) (injective H L₀) Z w
    (Sims.member_subtype ok Z.J) (allPoints X) le (τ.comp Z.J.subtype) p small R pass

end QIso.Supplement.LayerRequests

end

/-!
## The original prime policy

We use the same instance and the same fees as the original layer
counter. The estimate controls the number of matrix requests.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LayerRequests
open LayerBill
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
set_option synthInstance.maxSize 15300
set_option maxHeartbeats 6890000
set_option synthInstance.maxHeartbeats 370000

omit [Finite G] [DecidableEq Y] in
theorem methods_bound :
    Screened D (d := d) (z := z) (L := L) (m := 2^(H*d)) (B := B)
      (N := footprint G (2^(H*d)) (recursion L B z) T.board.degree)
      (chargeMethod D facts vol i large) (methodFee D facts vol i large)
      (2^(39*units (L*d))) := by
  let n := capacity d L H
  have a : 0 < n := by unfold n capacity; omega
  have b : 4*(L*d) ≤ n := by unfold n capacity; omega
  have w := linear (positive i.params)
  have y := (positive i.params).trans_le w
  have t := i.limit.trans (Nat.pow_le_pow_right (by decide) (height_control i.params i.win))
  have x := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 28 w)
  intro K _ _ f inj
  exact LayerRequests.hard D i.params large i.base
    (i.deg.trans (Nat.pow_le_pow_right (by decide) (by unfold n capacity; omega))) vol facts
    (supply D i.params large a b) y t (field i) x (fun _ k => MatrixCost.matched i.params i.win k) f inj

theorem digit :
    Global (LayerBill.perDigit D A O r facts vol distinct old i large)
      (2^(2*L*d^2/z)*2^(39*units (L*d))) := by
  have w := linear (positive i.params)
  have y := (positive i.params).trans_le w
  have t := i.limit.trans (Nat.pow_le_pow_right (by decide) (height_control i.params i.win))
  exact first D A O r facts.primitive vol i.params distinct old i.mass U i.base i.deg
    Z.cut.J (methods D facts vol i large) y t (field i) (chargeMethod D facts vol i large)
    (methodFee D facts vol i large) (methods_bound D facts vol i large)

end QIso.Supplement.LayerRequests

end
