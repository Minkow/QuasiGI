import Supplement.MixedDimension.Active
import Quasigroup.LayerBillGuide
import Quasigroup.LayerBillLive
import Quasigroup.LayerBillScreen

/-!
# Soluble and nonsoluble images
-/

/-!
## The first restriction and the soluble branch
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
open Adic

variable {G : Type u} [Group G] [Finite G] {I : Type u} [Finite I]
    {p a b c n N t l : ℕ} {σ : G →* Equiv.Perm I}
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)

/-- The index is not an extra charge on top of the number of
representatives. It only bounds the length of that list. -/
theorem sum_count {X : Type*} (L : List X) (f : X → ℕ) (fee : ∀ x, Bill (f x) c)
    (small : ∀ x, (fee x).requests ≤ n) :
    (Bill.sum L f fee).requests ≤ L.length*n := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons x L ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (small x) ih

section
variable {M : Type v} [AddCommGroup M] [DistribMulAction G M]
    {H : Subgroup G} {test : G → Bool} (hit : ∀ g, test g = true ↔ g ∈ H)
    (bound : H.index ≤ n) {solve : Solver H M} (d : Audit solve b)

theorem outer {fee : Detail d.read c} (small : Small fee l) :
    Small (LayerBill.outer hit ok bound d fee) (n*l) := by
  intro S P w
  let q := partition H (internal S) hit ok bound (internal_all S)
  refine (sum_count q.reps (fun t => (d.read q.keys (q.restricted P) (P.reset t w)).2.val)
    (fun t => fee q.keys (q.restricted P) (P.reset t w))
      (fun t => small _ _ _)).trans (Nat.mul_le_mul_right _ q.few)

end

def Within {q : Prepared σ p a} {g : Guide q b} (fee : Read g c) (l : ℕ) :=
  letI := perm σ (ZMod p)
  ∀ {V : Type u} [AddCommGroup V] [DistribMulAction G V] [Finite V],
    ∀ R : Section G (I → ZMod p) V, ∀ pass : ∀ s ∈ q.tests, wordAct V s [0,1,2] = 0,
      Small (fee R pass) l

omit [Finite I] in
theorem lift (r : Adic.Restriction σ p a n) (g : Guide r.localPlan b)
    {fee : Read g c} (small : Within (@fee) l) :
    Within (LayerBill.lifted ok r g (@fee)) (n*l) := by
  letI := perm σ (ZMod p)
  letI := perm (σ.comp r.H.subtype) (ZMod p)
  intro V _ _ _ X pass
  have y : ∀ s ∈ r.localPlan.tests, wordAct V s [0,1,2] = 0 :=
    fun s h => pass _ ⟨s,h,rfl⟩
  exact outer ok r.hit r.bound (g (X.restrict r.H) y) (small (X.restrict r.H) y)

open Mixed Soluble.Linear
variable [Fact p.Prime] (pos : 0 < t) (size : N ≤ 2^t) (hp : p ≤ 2^t)
    (cap : Nat.card I ≤ N)

theorem quiet {V : Type u} [AddCommGroup V] [DistribMulAction G V] [Finite V]
    (R : letI := perm σ (ZMod p); Section G (I → ZMod p) V)
    (s : IsSolvable (Image G V)) :
    Small (LayerBill.quiet ok pos size hp cap R s) (2^(39*t)) := by
  letI := perm σ (ZMod p)
  intro L P w
  have a := soluble ok (prime_killed σ R) ((permutation σ (ZMod p) cap).section_of R) s L P w
  apply a.trans
  have d := (degree σ cap R).trans size
  unfold MixedDimension.cost
  exact (Nat.mul_le_mul size (Nat.pow_le_pow_left d 10)).trans (by
    rw [←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega))

theorem all_quiet (s : IsSolvable σ.range) :
    Within (LayerBill.allQuiet (p := p) (a := a) ok pos size hp cap s) (2^(39*t)) := by
  letI := perm σ (ZMod p)
  intro V _ _ _ R _
  exact quiet ok pos size hp cap R (section_soluble σ s R)

end QIso.Supplement.LayerRequests

end

/-!
## The choice of flag after screening

For a soluble image use the coordinate flag. A matched row is
needed only when the actual image is not soluble.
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
open SliceLift
open Separation Planes.PlanarSL Cross
variable {ι : Type u} {W : ι → Type u} [∀ i, Group (W i)] {pn : ι → ℕ}
    {a b p : ℕ} [Fact p.Prime] (D : ∀ i, InnerLayer.Test (W i) (pn i) a b)
    (large : 256*(b+1)^3 < a) (idx : Fin 3 → ι)
attribute [local instance] InnerLayer.Test.field InnerLayer.Test.char

open Separation.Cover Subgroup
variable {G : Type u} [Group G] {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {z : ∀ i, W i →* C i}
    (d : Atlas π z pn a b)
variable [Finite G] [Fintype ι] [∀ i, Finite (W i)] [IsSolvable π.ker]

variable {D large d} (U : Menu D large d p)

open Short Tensor Mixed Soluble.Linear
variable {I : Type u} [Finite I] (σ : G →* Equiv.Perm I)
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    {N : ℕ} (bound : Nat.card I ≤ N)
variable {m : ℕ} (pos : 0 < m) (size : N ≤ 2^m) (hp : p ≤ 2^m)

section
variable {V : Type u} [AddCommGroup V] [DistribMulAction G V] {l c n : ℕ}

theorem reindex {x y : Task G V l} {e : Detail x c = Detail y c} {z : Detail y c}
    (eq : x = y) (h : Small z n) :
    Small (e.mpr z) n := by
  cases eq
  exact h

theorem change {x y : Solver G V} (e : x = y) (a : Audit y l)
    {f : Detail a.read c} (h : Small f n) :
    Small (LayerBill.retarget e a f) n := by
  subst x
  exact h

end

def LiveBound {h : Live U σ} {bills : LiveCost U σ h (2^(112*m))}
    (fee : ReadLive U σ bills) :=
  letI := Adic.perm σ (ZMod p)
  ∀ {V : Type u} [AddCommGroup V] [DistribMulAction G V] [Finite V],
    ∀ R : Section G (I → ZMod p) V, ∀ tor : ∀ y : V, p • y = 0,
    ∀ pass : ∀ v, wordAct V (back π z ∘ (U.covered v).t) [0,1,2] = 0,
    ∀ quiet : ∀ i, p ≠ pn i → Quiet π z (additiveRep G V) i,
    ∀ act : ∃ i : Match pn p, ¬Quiet π z (additiveRep G V) i.val,
    Small (fee R tor pass quiet act) (2^(39*m))

theorem menu (h : Live U σ) (bills : LiveCost U σ h (2^(112*m)))
    (fee : ReadLive U σ bills) (live : LiveBound U σ (@fee)) :
    Within (LayerBill.menu U σ ok bound pos size hp h bills fee) (2^(39*m)) := by
  letI := Adic.perm σ (ZMod p)
  intro V _ _ _ R pass
  have tor := prime_killed σ R
  dsimp only [LayerBill.menu]
  by_cases s : IsSolvable (Image G V)
  · rw [dif_pos s]
    apply reindex
    · simp only [byMenu,plan,dif_pos s]
    exact change _ _ (quiet ok pos size hp bound R s)
  rw [dif_neg s]
  apply reindex
  · simp only [byMenu,plan,dif_neg s]
  exact change _ _ (live R tor (fun v => pass _ ⟨Sum.inl v,rfl⟩)
    (filtered U tor pass) ((active_iff U tor pass).mp s))

end QIso.Supplement.LayerRequests

end

/-!
## Matched and absent rows

At a soluble image the coordinate flag needs no matching prime
bound. At a nonsoluble image the active branch has a matched row
and retains the original room condition for the tensor solver.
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
open AxisProduct
open Gluing Tensor AxisSteps Subgroup Separation InnerLayer SliceLift
variable {G : Type u} [Group G] {ι : Type u} {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {V : Type u} [AddCommGroup V] [DistribMulAction G V]
    {a b m p : ℕ} {pn : ι → ℕ} (d : Design π pn a b)
    (central : ⁅finalPart G a,π.ker⁆ ≤ (additiveRep G V).ker)

variable [Finite G] [Fintype ι]

open Mixed

variable (quiet : ∀ i, p ≠ pn i → component π a i ≤ (additiveRep G V).ker)

variable [Fact p.Prime] [IsSolvable π.ker] (large : 256*(b+1)^3 < a)
open Planes.PlanarSL

variable (pass : ∀ t : Fin 3 → Match pn p, wordAct V (d.family large t) [0,1,2] = 0)

variable {n : ℕ}

open AxisProduct.Geometry
variable [Finite V] (T : Geometry d large p m n)
    {c : ℕ} (facts : Problem.ClassicalFacts.{u,u,u} c) (track : Problem.Track.{u,w} p m G)
    (tor : ∀ x : V, p • x = 0)

open Soluble.Linear
variable {N : ℕ} (powers : Powers (additiveRep G V) N)

variable {I : Type u} [Finite I] (σ : G →* Equiv.Perm I) (cap : Nat.card I ≤ N)
    (R : letI := Adic.perm σ (ZMod p); Section G (I → ZMod p) V)
open Short Schreier Glue

variable {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    {j : ℕ} (pos : 0 < j) (size : N ≤ 2^j) (hp : p ≤ 2^j) (index : n ≤ 2^(28*j))

set_option maxHeartbeats 4660000
set_option synthInstance.maxHeartbeats 360000

theorem design (space : MatrixCost.Room p m j) :
    Within (LayerBill.design d large T facts track σ cap ok pos size hp index space)
      (2^(39*j)) := by
  unfold LayerBill.design
  apply menu
  letI := Adic.perm σ (ZMod p)
  intro W _ _ _ S _ z off _
  have e (i : ι) := intrinsic d.chart.full d.chart.central_perfect d.chart.onto_roof
    (additiveRep G W) (d.chart.axis_perfect i)
  intro L P w
  exact (active d (fun i r => (e i).mp (off i r)) large z T facts track σ cap S space size hp
    L P w index).2.1

theorem missing (v : Chart π pn a b) (missing : ∀ i, p ≠ pn i) :
    Within (LayerBill.noneActive large σ cap ok pos size hp v missing) (2^(39*j)) := by
  unfold LayerBill.noneActive
  apply menu
  letI := Adic.perm σ (ZMod p)
  intro _ _ _ _ _ _ _ _ act
  exact False.elim (act.elim fun i _ => missing i.val i.property.symm)

end QIso.Supplement.LayerRequests

end
