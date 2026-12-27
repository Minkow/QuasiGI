import Supplement.MixedDimension.Replay
import Supplement.MixedDimension.Flag
import Quasigroup.MatrixCostPair
import Quasigroup.LayerBillTrivial
import Quasigroup.LayerBillActive

/-!
# Matrix work on a single active digit
-/

/-!
## Two ways of entering the mixed solver

The pullback along the displayed pair and restriction to the
specified subgroup preserve the count. This includes the case
of trivial left action.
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
open AxisSteps Subgroup Mixed

section
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {H K : Subgroup G} {p N : ℕ}
set_option maxHeartbeats 980000

variable (r : Pair H K) (S : List G) (A : Actions H K V p N)

variable {Y : Type w} [MulAction G Y] {U : List Y} {m : ℕ}
    (base : Sims.Base (⊤ : Subgroup G) U) (deg : Nat.card Y ≤ m)
set_option synthInstance.maxHeartbeats 171000
set_option synthInstance.maxSize 8192

variable [Finite G] [Finite V] [Finite Y] [DecidableEq Y] [IsSolvable K]
    [Fact p.Prime] {oracle : MatrixSolver.{u,v,u} H V} {b : ℕ} (z : Charge oracle b)

theorem pair (P : Patch (groupOf S) V) (w : V) :
    (MatrixCost.pair r S A base deg z P w).requests ≤ MixedDimension.cost N (dim p V) := by
  letI := r.motion S V
  exact Requests.replay A z _ (r.input S base deg) (r.maps S A) (r.lifted S P) w

theorem billed {l : ℕ} (room : budget N (width V) ≤ l) (P : Patch (groupOf S) V) (w : V) :
    (MatrixCost.bill r S A base deg z room P w).requests ≤ MixedDimension.cost N (dim p V) :=
  pair r S A base deg z P w

end

open Soluble.Linear
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {C : Type w} [Group C] {D : Type r} [Group D]
    [DistribMulAction C M] [DistribMulAction D M]
    {p N b : ℕ} [Finite G] [Finite M] [DistribMulAction G M]
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    [Fact p.Prime]

theorem plain [Finite D] [IsSolvable D] (h : Actions C D M p N)
    {solve : MatrixSolver.{u,v,w} C M} (f : Maps G C D M) (z : Charge solve b) :
    Small (LayerBill.plain h f ok z) (MixedDimension.cost N (dim p M)) := by
  intro S P w
  let s : Input (groupOf S) := ⟨internal S,internal_all S,
    fun g L => member g.val (L.map (groupOf S).subtype),Sims.member_subtype ok _⟩
  exact Requests.replay h z _ s (f.restrict (groupOf S)) P w

theorem soluble (k : ∀ x : M, p • x = 0)
    (cy : Powers (additiveRep G M) N) (sol : IsSolvable (Image G M)) :
    Small (LayerBill.soluble ok k cy sol) (MixedDimension.cost N (dim p M)) := by
  letI := imageAct G M
  letI : Finite (Image G M) := Finite.of_surjective _ (additiveRep G M).rangeRestrict_surjective
  unfold LayerBill.soluble
  apply plain

end QIso.Supplement.LayerRequests

end

/-!
## The active digit

The ambient degree bounds the prime-field dimension even for a
section and even if the prime grows. Keep the actual geometric
index independently of this dimension.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4750000
set_option synthInstance.maxHeartbeats 352000
set_option synthInstance.maxSize 11800
open scoped Classical
namespace QIso.Supplement.LayerRequests
open LayerBill MixedDimension
open CallCost MatrixCost
open AxisProduct
open Gluing Tensor AxisSteps Subgroup Separation InnerLayer SliceLift
universe u v w t i j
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

variable {j : ℕ} (space : MatrixCost.Room p m j) (size : N ≤ 2^j) (hp : p ≤ 2^j)

omit [Finite G] in
include R cap in
theorem degree : dim p V ≤ N := by
  letI := Adic.perm σ (ZMod p)
  have h := R.size
  rw [Nat.card_fun,Nat.card_zmod] at h
  have prime := (Fact.out : p.Prime)
  exact (Nat.pow_le_pow_iff_right prime.one_lt).mp
    ((Nat.pow_log_le_self p Nat.card_pos.ne').trans (h.trans (Nat.pow_le_pow_right prime.pos cap)))

theorem local_count {l : ℕ} (room : budget N (width V) ≤ l)
    (S : List (source (extend T.keep))) (P : Patch (groupOf S) V) (w : V) :
    (MatrixCost.active d central quiet large pass T facts track tor powers room S P w).requests
      ≤ MixedDimension.cost N (dim p V) := by
  letI := AxisProduct.soluble (extend T.keep)
  exact billed (CutRouter.pair d.chart central (extend T.keep) T.route) S
    (T.acts d central large tor powers) (track.down _).ok track.points
    (geometry d central quiet large pass T facts track tor) room P w

theorem layer {W : Type u} [AddCommGroup W] [DistribMulAction G W] [Finite W]
    (Q : Section G V W) (irr : Simple G W) :
    Small (LayerBill.simple d quiet large pass T facts track σ cap R space size hp Q irr)
      (MixedDimension.cost N (dim p W)) := by
  letI := Adic.perm σ (ZMod p)
  let S := R.trans Q
  have k := prime_killed σ S
  have h (i : ι) (e : p ≠ pn i) := (quiet i e).trans (on_section Q)
  intro L P w
  exact local_count d (local_to_global k irr d.chart h) h large (fun t => Q.word_zero (pass t))
    T facts track k ((permutation σ (ZMod p) cap).section_of S)
    (mono (Nat.log_mono_right Q.size)) L P w

variable (L : List G) (P : Patch (groupOf L) V) (w : V)

theorem flag_count :
    (inside d quiet large pass T facts track σ cap R space size hp L P w).requests ≤
      n * (N * dim p V^10) := by
  unfold LayerBill.inside
  apply reps
  intro W _ _ _ Q irr
  exact layer d quiet large pass T facts track σ cap R space size hp Q irr

theorem active (idx : n ≤ 2^(28*j)) :
    let z := LayerBill.inside d quiet large pass T facts track σ cap R space size hp L P w
    z.requests ≤ n*N^11 ∧ z.requests ≤ 2^(39*j) ∧ z.work ≤ 2^(61*j) := by
  intro z
  have a := flag_count d quiet large pass T facts track σ cap R space size hp L P w
  have r : z.requests ≤ n*N^11 := by
    refine a.trans (Nat.mul_le_mul_left _ ?_)
    rw [pow_succ' N 10]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (degree σ cap R) _)
  have u : z.requests ≤ 2^(39*j) := by
    refine r.trans ((Nat.mul_le_mul idx (Nat.pow_le_pow_left size 11)).trans_eq ?_)
    rw [←pow_mul,←pow_add]
    congr 1
    omega
  refine ⟨r,u,z.limit.trans ((Nat.mul_le_mul_left _ u).trans_eq ?_)⟩
  rw [←pow_add]
  congr 1
  omega

end QIso.Supplement.LayerRequests

end
