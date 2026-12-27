import Supplement.MixedDimension.Requests
import Supplement.MixedDimension.Search
import Quasigroup.MatrixCostPrime
import Quasigroup.MatrixCostSuite

/-!
# The original recursive execution
-/

/-!
## The current pair of actions

The estimate follows the result of the existing split search on
the faithful image. No independence of the two projections or
solubility of the source group is required.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Requests
open Short Schreier Glue Gluing Tensor Soluble.Linear Mixed MatrixCost MixedDimension
universe u v w r t
set_option maxHeartbeats 855000
set_option synthInstance.maxHeartbeats 137000
set_option synthInstance.maxSize 10400

variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {C : Type w} [Group C] {D : Type r} [Group D]
    [DistribMulAction C M] [DistribMulAction D M]
    {p a b N n e : ℕ}

def EarlierFits {f : Smaller.{u,v,w} C p N n} (rec : Subcalls f b) : Prop :=
  ∀ (X : Type v) [AddCommGroup X] [Finite X] [DistribMulAction C X] (less : width X < n)
    (S : Type v) [Group S] [Finite S] [IsSolvable S] [DistribMulAction S X]
    (a : Actions C S X p N) (y : MatrixSolver.{u,v,w} C X) (z : Charge y b),
      Fits p (rec X less S a y z)

variable [Fact p.Prime] [Finite M] {s : MatrixSolver.{u,v,w} C M}
    {f : Smaller.{u,v,w} C p N (width M)} {rec : Subcalls f b}
    (ih : EarlierFits rec)

include ih

section
variable {S : Type v} [Group S] [Finite S] [IsSolvable S] [DistribMulAction S M]
    (h : Actions C S M p N) (fee : Charge s b) {U : AddSubgroup M}
open Family

theorem quotient (z : Soluble.Linear.Invariant (additiveRep S M) U) :
    Fits p (MatrixCost.divide h fee rec z) := by
  let l := h.invariant z.preserved
  let r : InvariantUnder S U := z.stable
  have t := smaller z.positive z.proper
  letI := onQuot l
  letI := onQuot r
  letI := Section.subAction l
  letI := Section.subAction r
  exact cut l r
    (ih _ t.2 S (h.quot l r) _ (MatrixCost.restrict (Section.quotient l (Section.neutral C M)) fee))
    (ih _ t.1 S (h.part l r) _ (MatrixCost.restrict (Section.subspace l) fee))

theorem sum (z : OrbitSum (additiveRep S M) U) :
    Fits p (MatrixCost.permute h fee rec z) := by
  unfold MatrixCost.permute
  apply permuted
  intro i
  let l := block_left h z i
  let r := block_right i
  letI := Section.subAction l
  letI := Section.subAction r
  have t : width (slot i) < width M :=
    lt_of_eq_of_lt (congrArg (Nat.log 2) (block_order i)) (smaller z.positive z.proper).1
  exact @ih (slot i) _ _ (Section.subAction l) t (stabilizes i) _ _ _ (Section.subAction r)
    ((h.subgroup _).part l r) (s.down (Section.subspace l)) (MatrixCost.restrict (Section.subspace l) fee)

theorem dispatch [Nontrivial M] (z : Soluble.Search.Answer (additiveRep S M) N (width M + 1))
    (small : Limit p z) :
    Fits p (MatrixCost.dispatch h fee rec (Mixed.choice z)) := by
  cases z with
  | cut _ z => exact quotient ih h fee z
  | blocks _ z => exact sum ih h fee z
  | small bound => exact terminal fee bound small

end

variable [Finite D] [IsSolvable D] (h : Actions C D M p N) (fee : Charge s b)

open Cross Soluble.Search
theorem decision [Nontrivial M] [DecidableEq M] [Finite G] [DistribMulAction G M]
    (V : Samples M (width M+1)) (x : Input G) (q : Maps G C D M)
    (room : Nat.card G < 2^(n+1)) (P : Patch G M) (w : M) :
    (MatrixCost.decision h fee rec V x q room P w).requests ≤ cost N (dim p M) := by
  let E := q.right.range
  letI := imageAct E M
  haveI : Finite (Image E M) := Finite.of_surjective _ (additiveRep E M).rangeRestrict_surjective
  haveI : IsSolvable (Image E M) :=
    solvable_of_surjective (additiveRep E M).rangeRestrict_surjective
  let a := (h.subgroup E).image
  let i := image_injective E M
  let src := V.source _ i x q.actual.image.right q.onto room
  have size : Cross.Small M p (width M+1) := ⟨h.killed,width_small M⟩
  exact dispatch ih a fee _ (schedule i size a.cycle src) G x q.actual.image P w

end QIso.Supplement.Requests

end

/-!
## Requests in the unchanged program

The original counter includes the unused part of the allowance
at each visited block leaf. Its replay counts actual matrix
requests separately. Bound that second number along the same
recursion, without changing the program or its counter.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Requests
open Short Schreier Glue Gluing Tensor Soluble.Linear Mixed MatrixCost MixedDimension
universe u v w r t
set_option maxHeartbeats 855000
set_option synthInstance.maxHeartbeats 137000
set_option synthInstance.maxSize 10400

variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {C : Type w} [Group C] {D : Type r} [Group D]
    [DistribMulAction C M] [DistribMulAction D M]
    {p a b N n e : ℕ}

private theorem transport {x y : Program.{u,v,w,r} C D M N} (eq : x = y)
    {e : Invoice x b = Invoice y b} {z : Invoice y b} (fit : Fits p z) :
    Fits p (e.mpr z) := by
  cases eq
  exact fit

section
variable [Fact p.Prime] [Finite M] [Finite D] [IsSolvable D]
    {s : MatrixSolver.{u,v,w} C M} {f : Smaller.{u,v,w} C p N (width M)}
    {rec : Subcalls f b} (ih : EarlierFits rec) (h : Actions C D M p N) (fee : Charge s b)

include ih in
theorem next : Fits p (MatrixCost.next h fee rec) := by
  unfold MatrixCost.next
  apply transport (Mixed.when_prime h s f)
  dsimp only [id]
  by_cases t : Subsingleton M
  · rw [dif_pos t]
    apply transport (by unfold primeStep; rw [dif_pos t])
    intro J _ _ _ x q P w
    exact Nat.zero_le _
  rw [dif_neg t]
  haveI : Nontrivial M := not_subsingleton_iff_nontrivial.mp t
  apply transport (by unfold primeStep; rw [dif_neg t])
  intro J _ _ _ x q P w
  exact decision ih h fee _ x q _ P w

end

theorem descend (C : Type w) [Group C] (p N b n : ℕ) [Fact p.Prime] :
    EarlierFits (MatrixCost.descend.{u,v,w} C p N b n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X _ _ _ less S _ _ _ _ a y z
    rw [MatrixCost.descend.eq_1]
    exact transport (Mixed.suite.eq_1 C p N n X less S a y) (next (ih _ less) a z)

variable [Fact p.Prime] [Finite M] [Finite D] [IsSolvable D]
    (h : Actions C D M p N) {s : MatrixSolver.{u,v,w} C M} (fee : Charge s b)

theorem replay : Fits p (MatrixCost.replay h fee) :=
  next (descend C p N b (width M)) h fee

theorem measured [Module (ZMod p) M] [Finite G] [DistribMulAction G M]
    (x : Input G) (q : Maps G C D M) (P : Patch G M) (w : M) :
    let z := MatrixCost.replay h fee G x q P w
    let a := Module.finrank (ZMod p) M
    z.requests ≤ N * a^10 ∧ z.work ≤ b*z.requests ∧ z.work ≤ b*(N*a^10) := by
  intro z a
  have bound : z.requests ≤ N*a^10 := by
    unfold a
    rw [←dim_eq]
    exact replay h fee G x q P w
  exact ⟨bound,z.limit,z.limit.trans (Nat.mul_le_mul_left _ bound)⟩

end QIso.Supplement.Requests

end
