import Quasigroup.TransitiveBound
import Supplement.TableWeight.Linear

/-!
# Soluble transitive normal subgroups

Pass to an elementary abelian normal image on a single cell.
Every simple coordinate detected there is charged against the
linear image. The rest factor through the action on cells.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.TableWeight
open Subgroup Equiv Finset Factors Diagonal Overlap
universe u
variable {k : ℝ}
variable {I : Type u} {T : I → Type u} [∀ i, Group (T i)] [∀ i, IsSimpleGroup (T i)]
    [∀ i, Finite (T i)] {G : Type u} [Group G] {S : Finset I} {f : ∀ i, G →* T i}
    {α : Type u} {ρ : G →* Perm α} {R M : Subgroup G} {p : ℕ}
    (order : Priced weight.{u}) (jp : LinearPrice weight.{u} k)

include order jp

theorem transitive_linear [M.Normal] [Finite α] [Nonempty α]
    (nonab : ∀ i, Nonabelian (T i)) (e : ElementaryImage ρ M p)
    (h : Transitive ρ M) (j : Joint S f) (zero : ∀ i ∈ S, M ≤ (f i).ker)
    (acts : ∀ i ∈ S, ρ.ker ≤ (f i).ker) :
    ∑ i ∈ S, value (T i) ≤ k * Real.logb 2 (Nat.card α) := by
  obtain ⟨φ,hφ⟩ := e.linearize h
  have le (i : I) (hi : i ∈ S) : φ.ker ≤ (f i).ker := by
    intro g hg
    obtain ⟨m,hm,eq⟩ := hφ g hg
    exact MonoidHom.mem_ker.mpr ((Diagonal.forced_value (acts i hi) eq).trans
      (MonoidHom.mem_ker.mp (zero i hi hm)))
  obtain ⟨F,hF⟩ := j.descend φ le
  have he := (joint nonab hF).trans
    (linear order jp (p := p) ⟨e.prime,e.abelian,e.exponent⟩ φ.range)
  rwa [bits,e.regular h] at he

theorem block [Finite α]
    (nonab : ∀ i, Nonabelian (T i)) (joint : Joint S f)
    (trans : Transitive ρ R) (zero : ∀ i ∈ S, R ≤ (f i).ker)
    (acts : ∀ i ∈ S, ρ.ker ≤ (f i).ker)
    [M.Normal] (le : M ≤ R) (e : ElementaryImage ρ M p)
    (b : Cells.Index ρ M) :
    let P := Cells.system ρ M
    ∑ i ∈ S.filter (fun i => ¬ P.K ≤ (f i).ker), value (T i) ≤
      k * Real.logb 2 (Nat.card ↥(P.Fibre b)) := by
  let P := Cells.system ρ M
  let D := S.filter (fun i => ¬ P.K ≤ (f i).ker)
  letI : Finite (Cells.Index ρ M) := Finite.of_surjective _ P.onto
  letI := P.one_fibre b
  have sub : D ⊆ S := filter_subset _ _
  have j : Joint D (restrict f P.K) := joint.normal_slice nonab sub (fun _ hi => (mem_filter.mp hi).2)
  refine transitive_linear order jp nonab (P.part_elementary b e) (Cells.part_transitive ρ M b) j ?_ ?_
  · intro i hi g hg
    exact zero i (sub hi) (le hg)
  · intro i hi
    exact P.read _ (nonab i) trans (zero i (sub hi)) (acts i (sub hi)) (j.onto hi) b

variable [Finite G] [R.Normal] [IsSolvable R]

/-- Only inclusion of R in the kernel is required. In particular the
action on the set of blocks need not be faithful. -/
theorem transitive [Finite α] [Nonempty α] (nonab : ∀ i, Nonabelian (T i)) (joint : Joint S f)
    (trans : Transitive ρ R) (zero : ∀ i ∈ S, R ≤ (f i).ker)
    (acts : ∀ i ∈ S, ρ.ker ≤ (f i).ker) :
    ∑ i ∈ S, value (T i) ≤ k * Real.logb 2 (Nat.card α) := by
  induction hcard : Nat.card α using Nat.strong_induction_on generalizing α S with
  | h n ih =>
    by_cases moved : R ≤ ρ.ker
    · rw [trivial_joint trans acts moved joint,sum_empty,← hcard]
      exact mul_nonneg (by linarith [jp.floor]) (Real.logb_nonneg (by norm_num)
        (by exact_mod_cast (Nat.card_pos (α := α))))
    obtain ⟨M,p,hn,le,m,e⟩ := visible moved
    let P := Cells.system ρ M
    let B := Cells.Index ρ M
    letI : Finite B := Finite.of_surjective _ P.onto
    let b := P.q (Classical.arbitrary α)
    letI : Nonempty B := ⟨b⟩
    let D := S.filter (fun i => P.K ≤ (f i).ker)
    have sub : D ⊆ S := filter_subset _ _
    have smaller : Nat.card B < n := hcard ▸ Cells.fewer ρ M m trans
    have outer : ∑ i ∈ D, value (T i) ≤ k * Real.logb 2 (Nat.card B) :=
      ih _ smaller (joint.subset sub) (P.transitive trans)
        (fun i hi => zero i (sub hi)) (fun i hi => (mem_filter.mp hi).2) rfl
    have inner := block order jp nonab joint trans zero acts le e b
    rw [← hcard,P.split_size trans b,mul_add,←sum_filter_add_sum_filter_not S
      (fun i => P.K ≤ (f i).ker) (fun i => value (T i))]
    exact add_le_add outer inner

end QIso.Supplement.TableWeight
