import Supplement.MixedDimension.Bill
import Quasigroup.MatrixCostTerminal
import Quasigroup.MatrixCostCut
import Quasigroup.MatrixCostBlocks

/-!
# Actual requests at a leaf, a split and a block orbit
-/

/-!
## Actual requests in the archived program

This estimate is for the existing replay. Its block reserve is left
intact. At a terminal we bound the length of the original tour by
injecting its representatives into the current soluble image.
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

def Fits (p : ℕ) {z : Program.{u,v,w,r} C D M N} (R : Invoice z b) : Prop :=
  ∀ (J : Type u) [Group J] [Finite J] [DistribMulAction J M]
    (x : Input J) (f : Maps J C D M) (P : Patch J M) (w : M),
      (R J x f P w).requests ≤ cost N (dim p M)

private theorem unpack {A B : Prop} {X : Type*} (h : A ∧ B) (u : A → B → X) :
    And.casesOn (motive := fun _ => X) h u = u h.1 h.2 := by
  cases h
  rfl

section
variable [DistribMulAction G M] [Finite D]

theorem tour_bound (f : Maps G C D M) (bound : Nat.card D ≤ a) (x : Input G) :
    (Mixed.enumerate f bound x).reps.length ≤ Nat.card D := by
  have small (c : ℕ) (lim : Nat.card D ≤ c) : Schreier.Small (groupOf x.gens) f.right.ker c :=
    by_values f.right lim fun _ _ _ _ e => MonoidHom.mem_ker.mpr
      (by rw [map_mul,map_inv,e,inv_mul_cancel])
  have ok : ∀ g, decide (f.right g = 1) = true ↔ g ∈ f.right.ker :=
    fun _ => decide_eq_true_iff
  have h := (Schreier.closed ok (small a bound)).1
  rw [Mixed.enumerate,Patch.buildRestriction,unpack]
  exact small _ le_rfl _ h.inside h.unique

end

theorem terminal [Finite D] [Finite M] [Nontrivial M] {s : MatrixSolver.{u,v,w} C M}
    (fee : Charge s b) (bound : Nat.card D ≤ maxImage N (width M))
    (new : Nat.card D ≤ dim p M^10 * N) :
    Fits p (MatrixCost.terminal fee bound) := by
  intro J _ _ _ x f P w
  rw [terminal_count,cost,mul_comm N]
  exact (tour_bound f bound x).trans new

section
variable [Finite G] [DistribMulAction G M] {U : AddSubgroup M}
variable (P : Patch G M) (w : M) (h : InvariantUnder G U) (top : P.Upper w h a) (bot : P.Lower h e)
    (hi : letI := (P.bySpace h).act; Bill top.calls b)
    (lo : letI := P.subaction h; ∀ S gen v, Bill (bot S gen v).calls b)

theorem split {i j : ℕ} (above : hi.requests ≤ i)
    (below : ∀ S gen v, (lo S gen v).requests ≤ j) :
    (splitBill P w h top bot hi lo).requests ≤ i+j := by
  letI := (P.bySpace h).act
  rcases top with ⟨⟨ans,ok⟩,cnt,le⟩
  cases ans with
  | no => exact above.trans (Nat.le_add_right _ _)
  | yes g T =>
    letI := P.subaction h
    exact Nat.add_le_add above (below _ _ _)

end

variable [Fact p.Prime] {U : AddSubgroup M} (l : InvariantUnder C U) (r : InvariantUnder D U)
    [Finite M] {up : QuotientProgram.{u} l r N} {down : SubspaceProgram.{u} l r N}

theorem cut {upper : letI := onQuot l; letI := onQuot r; Invoice up b}
    {lower : letI := Section.subAction l; letI := Section.subAction r; Invoice down b}
    (hu : letI := onQuot l; letI := onQuot r; Fits p upper)
    (hl : letI := Section.subAction l; letI := Section.subAction r; Fits p lower) :
    Fits p (MatrixCost.cut l r upper lower) := by
  intro J _ _ _ x f P w
  let t := f.keeps l r
  letI := onQuot l
  letI := onQuot r
  letI := Section.subAction l
  letI := Section.subAction r
  letI := (P.bySpace t).act
  letI := P.subaction t
  apply le_trans _ (sub_cost U)
  unfold MatrixCost.cut
  apply split
  · apply hu
  intro S gen v
  apply hl

end QIso.Supplement.Requests

end

/-!
## Permuted sums in the original matrix replay

The weighted traversal makes the same early exits as the unweighted
one. Bound what is actually issued at each visited leaf instead of
charging the old reserve for every such visit.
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

section
open Soluble
variable {I : Type r} [DecidableEq I] [MulAction G I] (atom : Atomic G I)
    (charge : G → List G → I → Bill n b) (member : G → List G → Bool)
    (u : G) (S : List G) (L : List I)

theorem collected (small : ∀ t T i, (charge t T i).requests ≤ a) :
    (gather atom charge member u S L).requests ≤
      (Soluble.execute atom member u S L).leaves * a := by
  have h := MaskMeter.comparable atom (track atom (fun t T i => (charge t T i).requests))
    (fun _ _ _ => rfl) small member u S L
  exact h.cost.trans_eq (Nat.mul_comm ..)

end

open Family
variable [Finite M] {U : AddSubgroup M} (h : Actions C D M p N)
    (z : OrbitSum (additiveRep D M) U) {child : ∀ i : Block D U, BlockProgram.{u} h z i}
    {fee : ∀ i : Block D U, letI := Section.subAction (block_left h z i)
                            letI := Section.subAction (block_right i)
                            Invoice (child i) b}
    (ih : ∀ i : Block D U, letI := Section.subAction (block_left h z i)
                           letI := Section.subAction (block_right i)
                           Fits p (fee i))

include ih

theorem fixed [Finite G] [DistribMulAction G M] (x : Input G) (f : Maps G C D M)
    (P : Patch G M) (w : M) (t : G) (S : List G) (i : Block D U) :
    (MatrixCost.single h z fee x f P w t S i).requests ≤ cost N (dim p U) := by
  letI := f.indexAction (Block D U)
  unfold MatrixCost.single
  by_cases fix : ∀ g ∈ groupOf S, g • i = i
  · rw [dif_pos fix]
    let l := block_left h z i
    let r := block_right i
    let k := stays h z f S i fix
    letI := Section.subAction l
    letI := Section.subAction r
    letI := Section.subAction k
    have eq : dim p (slot i) = dim p U := congrArg (Nat.log p) (block_order i)
    exact (ih i _ (x.localize S) ((fixedMaps f i fix).part l r k)
      (projected h z f S i fix P) (z.proj i (P.reset t w))).trans_eq (congrArg (cost N) eq)
  rw [dif_neg fix]
  exact Nat.zero_le _

theorem permuted [Fact p.Prime] [IsSolvable D] :
    Fits p (MatrixCost.blocks h z fee) := by
  intro J _ _ _ x f P w
  letI := f.indexAction (Block D U)
  let rd := readings h z f
  let ch := singleBlock h z child x f P w
  let L := (Finset.univ : Finset (Block D U)).toList
  have inv : Soluble.Invariant x.gens L.toFinset := by
    intro g _ i _
    simp [L]
  have visit := execute (rd.atom P w ch) x.test (rd.local_test P w)
    (rd.single P w ch) 1 inv (f.indices (Block D U) x.gens)
  have bound := visit.2.2
  simp only [L,Finset.toList_toFinset,Finset.card_univ] at bound
  have read := collected (rd.atom P w ch) (MatrixCost.single h z fee x f P w)
    x.member 1 x.gens L (fixed h z ih x f P w)
  exact read.trans ((Nat.mul_le_mul_right _ bound).trans (orbit_cost z))

end QIso.Supplement.Requests

end
