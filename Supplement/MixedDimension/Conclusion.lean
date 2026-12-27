import Supplement.MixedDimension.Bill
import Quasigroup.MixedChildren
import Quasigroup.MixedTerminal
import Supplement.MixedDimension.Search
import Quasigroup.MixedTheorem

/-!
# Solving the same equations with the dimension bound
-/

/-!
## Counting the original block and restriction operations

Use the full allowance for every visited singleton in a permuted
sum. The pure matrix solver is called once for a whole request.
No internal tensor computation is included in this count.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.MixedDimension
open Short Schreier Glue Gluing Tensor Soluble.Linear Mixed
universe u v w r t
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {C : Type w} [Group C] {D : Type r} [Group D]
    [DistribMulAction C M] [DistribMulAction D M]
    {p a b N : ℕ}

abbrev Plan (C : Type w) [Group C] (D : Type r) [Group D]
    (M : Type v) [AddCommGroup M] [DistribMulAction C M] [DistribMulAction D M] (p N : ℕ) :=
  ∀ (J : Type u) [Group J] [Finite J] [DistribMulAction J M], Input J → Maps J C D M →
    ∀ (P : Patch J M) (w : M), P.Counted w (bill N (dim p M))

abbrev Earlier (C : Type w) [Group C] (p N n : ℕ) :=
  ∀ (X : Type v) [AddCommGroup X] [Finite X] [DistribMulAction C X],
    width X < n → ∀ (S : Type v) [Group S] [Finite S] [IsSolvable S] [DistribMulAction S X],
      Actions C S X p N → MatrixSolver.{u,v,w} C X → Plan.{u,v,w,v} C S X p N

section
variable {I : Type r} [Fintype I] [DecidableEq I] [MulAction G I]
    [Finite G] [DistribMulAction G M] (r : Readings G M I)
    (P : Patch G M) (w : M) (atom : r.Leaf P w b) (x : Input G)

theorem positions (sol : Soluble.SolubleOn x.gens I) :
    let y := r.run P w atom x
    y.nodes ≤ Fintype.card I^7 ∧ y.leaves ≤ Fintype.card I^6 := by
  have inv : Soluble.Invariant x.gens (Finset.univ : Finset I).toList.toFinset := by
    intro g _ i _
    simp
  have w' := execute (r.atom P w atom) x.test (r.local_test P w)
    (r.single P w atom) 1 inv sol
  simpa only [Finset.toList_toFinset,Finset.card_univ] using w'.2

def run (sol : Soluble.SolubleOn x.gens I) : P.Counted w (Fintype.card I^6 * b) :=
  let z := r.onBlocks P w atom x sol
  ⟨z.reply,z.calls,Nat.mul_le_mul_right b (positions r P w atom x sol).2⟩

end

section
variable [Finite M] [Fact p.Prime] [Finite D] (h : Actions C D M p N)
    (solve : MatrixSolver.{u,v,w} C M)

def finish [Nontrivial M] (limit : Nat.card D ≤ dim p M^10 * N) :
    Plan.{u,v,w,r} C D M p N := by
  intro J _ _ _ x q P w
  let d := enumerate q limit x
  let k := solve M (Section.same C M) _ (x.sub q.right.ker d.generators d.generates)
    (q.left.comp q.right.ker.subtype) (left_only q) (P.on q.right.ker)
  let z := d.combineCalls P w fun t => (P.on q.right.ker).single t (le_refl 1) (k t)
  exact z.widen (by rw [mul_one]; exact leaf (pos h.killed))

end

section
variable [Finite M] [Fact p.Prime] {S : Type v} [Group S] [Finite S] [IsSolvable S]
    [DistribMulAction S M] (h : Actions C S M p N) (solve : MatrixSolver.{u,v,w} C M)
    (earlier : Earlier.{u,v,w} C p N (width M)) {U : AddSubgroup M}

def divide (z : Soluble.Linear.Invariant (additiveRep S M) U) :
    Plan.{u,v,w,v} C S M p N := by
  let l := h.invariant z.preserved
  let r : InvariantUnder S U := z.stable
  have t := smaller z.positive z.proper
  letI := onQuot l
  letI := onQuot r
  letI := Section.subAction l
  letI := Section.subAction r
  let up := earlier _ t.2 S (h.quot l r) (solve.down (Section.quotient l (Section.neutral C M)))
  let down := earlier _ t.1 S (h.part l r) (solve.down (Section.subspace l))
  intro J _ _ _ x f P w
  let keep := f.keeps l r
  letI := (P.bySpace keep).act
  let y := up J x (f.quot l r keep) (P.bySpace keep).descend (QuotientAddGroup.mk' U w)
  apply Patch.Counted.widen _ (sub U)
  apply P.countedSplit w keep y
  letI := P.subaction keep
  intro T gen
  let H := P.through keep
  let k := (f.restrict H).part l r (fun g => keep g.val)
  exact down H (x.sub H T gen) k (P.restricted keep)

open Family

def permute (z : OrbitSum (additiveRep S M) U) : Plan.{u,v,w,v} C S M p N := by
  intro J _ _ _ x f P w
  letI := f.indexAction (Block S U)
  let rd := readings h z f
  have make : rd.Leaf P w (bill N (dim p U)) := by
    intro t A i fix
    let l := block_left h z i
    let r := block_right i
    let k := stays h z f A i fix
    letI := Section.subAction l
    letI := Section.subAction r
    letI := Section.subAction k
    have lt := lt_of_eq_of_lt (congrArg (Nat.log 2) (block_order i)) (smaller z.positive z.proper).1
    let child := @earlier (slot i) _ _ (Section.subAction l) lt (stabilizes i)
      _ _ _ (Section.subAction r) ((h.subgroup _).part l r)
      (solve.down (Section.subspace l))
    let y := child _ (x.localize A) ((fixedMaps f i fix).part l r k)
      (projected h z f A i fix P) (z.proj i (P.reset t w))
    have eq : dim p (slot i) = dim p U := congrArg (Nat.log p) (block_order i)
    exact charged (y.widen (congrArg (bill N) eq).le) (projected_eq h z f A i fix P w t)
  exact (run rd P w make x (f.indices (Block S U) x.gens)).widen (orbit z)

end
end QIso.Supplement.MixedDimension

end

/-!
## Commuting actions with the dimension budget

Use the actual soluble image of the current subgroup on the current
section. The search for a split is unchanged. Only the allowance
charged at each visited block leaf differs from the old account.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.MixedDimension
open Short Schreier Glue Gluing Tensor Soluble.Linear Mixed
universe u v w r t
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {C : Type w} [Group C] {D : Type r} [Group D]
    [DistribMulAction C M] [DistribMulAction D M]
    {p a b N : ℕ}

open Cross Soluble.Search
variable [Fact p.Prime] [Finite M]

section
variable {S : Type v} [Group S] [Finite S] [IsSolvable S] [DistribMulAction S M]

def select [Nontrivial M] (h : Actions C S M p N) (solve : MatrixSolver.{u,v,w} C M)
    (ih : Earlier.{u,v,w} C p N (width M)) (q : Answer (additiveRep S M) N a)
    (bound : Limit p q) : Plan.{u,v,w,v} C S M p N := by
  cases q with
  | cut _ z => exact divide h solve ih z
  | blocks _ z => exact permute h solve ih z
  | small _ => exact finish h solve bound

end

variable [Finite D] [IsSolvable D]

def step (h : Actions C D M p N) (solve : MatrixSolver.{u,v,w} C M)
    (ih : Earlier.{u,v,w} C p N (width M)) : Plan.{u,v,w,r} C D M p N := by
  by_cases t : Subsingleton M
  · intro J _ _ _ x f P y
    exact ⟨(Mixed.zero (N := N) J x f P y).reply,0,Nat.zero_le _⟩
  haveI : Nontrivial M := not_subsingleton_iff_nontrivial.mp t
  have size : Cross.Small M p (width M + 1) := ⟨h.killed,width_small M⟩
  let V := Samples.ofSmall size
  intro J _ _ _ x f
  let E := f.right.range
  letI := imageAct E M
  haveI : Finite (Image E M) := Finite.of_surjective _ (additiveRep E M).rangeRestrict_surjective
  haveI : IsSolvable (Image E M) :=
    solvable_of_surjective (additiveRep E M).rangeRestrict_surjective
  let a := (h.subgroup E).image
  let i := image_injective E M
  let src := V.source _ i x f.actual.image.right f.onto
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.card J))
  let q := search i size a.cycle src
  exact select a solve ih q.answer (schedule i size a.cycle src) J x f.actual.image

def suite (C : Type w) [Group C] (p N n : ℕ) [Fact p.Prime] : Earlier.{u,v,w} C p N n := by
  intro X _ _ _ less S _ _ _ _ h solve
  exact step h solve (suite C p N (width X))
termination_by n
decreasing_by assumption

variable (h : Actions C D M p N) (solve : MatrixSolver.{u,v,w} C M)

def mixed : Plan.{u,v,w,r} C D M p N :=
  step h solve (suite C p N (width M))

def original_limit : Program.{u,v,w,r} C D M N :=
  fun J _ _ _ x f P w =>
    (mixed h solve J x f P w).widen (reserve (binary p M))

variable [Finite G] [DistribMulAction G M] (x : Input G) (f : Maps G C D M)
    (P : Patch G M) (w : M)

theorem complete [Module (ZMod p) M] :
    let z := mixed h solve G x f P w
    z.calls ≤ (1+N) * Module.finrank (ZMod p) M ^ 10 ∧
      ∀ g, P.error g = w ↔ z.reply.val.denotes g := by
  intro z
  exact ⟨by rw [←dim_eq]; exact z.within,z.reply.property⟩

/-- Return the smaller count through the old interface, without
padding the number of calls to the old allowance. -/
theorem original_bound :
    let z := original_limit h solve G x f P w
    z.calls = (mixed h solve G x f P w).calls ∧
      z.calls ≤ bill N (dim p M) ∧ z.calls ≤ budget N (width M) :=
  ⟨rfl,(mixed h solve G x f P w).within,(original_limit h solve G x f P w).within⟩

/-- Equality of the solution sets, without identifying the counters,
the list of generators, or the representatives. -/
theorem agrees (g : G) :
    (mixed h solve G x f P w).reply.val.denotes g ↔
      (Mixed.mixed h solve G x f P w).reply.val.denotes g :=
  ((mixed h solve G x f P w).reply.property g).symm.trans
    ((Mixed.mixed h solve G x f P w).reply.property g)

end QIso.Supplement.MixedDimension

end
