import Supplement.RootSystem.Chart
import Supplement.Bruhat.Positive

/-!
# Collection by height

An upper set contains all roots at heights above any of
its members. Removing a root of minimum height leaves an
upper set normalized by the omitted group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.RootSystem
open Hexagon Subgroup SimplyLaced Panels
universe u v w
variable {I : Type u} {R : Type w} {K : I → Type v} [∀ i, Field (K i)]
  {G : Type v} [Group G] {P : Frame I K G}

namespace Chart
variable (D : Chart P R)

def block (S : Finset R) := ⨆ x ∈ S, D.A x

variable {S T : Finset R} {x : R} {M : Subgroup G}

theorem in_block (h : x ∈ S) : D.A x ≤ D.block S :=
  le_iSup_of_le x (le_iSup_of_le h le_rfl)

theorem block_le (h : ∀ x ∈ S, D.A x ≤ M) : D.block S ≤ M :=
  iSup_le fun x => iSup_le (h x)

theorem block_mono (h : S ⊆ T) : D.block S ≤ D.block T :=
  D.block_le fun _ m => D.in_block (h m)

theorem move_block (g : G) (h : ∀ x ∈ S, move g (D.A x) ≤ M) :
    move g (D.block S) ≤ M := by
  change (D.block S).map (MulAut.conj g).toMonoidHom ≤ M
  simp only [block,Subgroup.map_iSup]
  exact iSup_le fun x => iSup_le (h x)

theorem remove (h : x ∈ S) : D.block S = D.A x ⊔ D.block (S.erase x) := by
  refine le_antisymm (D.block_le ?_) (sup_le (D.in_block h) (D.block_mono (Finset.erase_subset _ _)))
  intro y m
  by_cases n : y = x
  · subst y; exact le_sup_left
  exact (D.in_block (Finset.mem_erase.mpr ⟨n,m⟩)).trans le_sup_right

@[simp] theorem block_empty : D.block ∅ = ⊥ :=
  eq_bot_iff.mpr (D.block_le fun x m => (Finset.notMem_empty x m).elim)

theorem normalized [Finite G] (h : ∀ y ∈ S, ⁅M,D.A y⁆ ≤ D.block S) :
    M ≤ (D.block S).normalizer := by
  intro g hg
  have k : D.block S ≤ (D.block S).comap (MulAut.conj g).toMonoidHom := by
    apply D.block_le
    intro y hy a ha
    have e := (D.block S).mul_mem (h y hy (commutator_mem_commutator hg ha)) (D.in_block hy ha)
    rw [commutatorElement_def,inv_mul_cancel_right] at e
    exact e
  exact mem_normalizer_fintype (fun _ t => k t)

def Upper (S : Finset R) : Prop := ∀ r ∈ S, ∀ t, D.ht r < D.ht t → t ∈ S

theorem tail (a : D.Upper S) (b : ∀ y ∈ S, D.ht x ≤ D.ht y) :
    D.Upper (S.erase x) := by
  intro r h t e
  have k := (Finset.mem_erase.mp h).2
  exact Finset.mem_erase.mpr ⟨fun z => (not_lt_of_ge (b r k)) (z ▸ e),a r k t e⟩

theorem normal_tail [Finite G] (a : D.Upper S) (m : x ∈ S) :
    D.A x ≤ (D.block (S.erase x)).normalizer := by
  apply D.normalized
  intro r _
  apply (D.collect x r).trans
  refine iSup₂_le fun t e => D.in_block (Finset.mem_erase.mpr ⟨?_,a x m t e.1⟩)
  exact fun z => (lt_irrefl (D.ht x)) (z ▸ e.1)

end Chart

end QIso.Supplement.RootSystem
