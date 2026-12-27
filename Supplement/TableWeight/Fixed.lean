import Quasigroup.Support

/-!
# A point stabilizer and two copies of the common fixed set

Let a subgroup move x and let some nonidentity element of that
subgroup fix x. The common fixed set and its left translate by x
are disjoint. The one element fixes both sets, so the common fixed
set has size at most one quarter of the table.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.TableWeight
open Equiv Finset
universe u v
variable {G : Type u} [Group G] {α : Type v} [Fintype α] (P : Table α)
    (ρ : G →* Perm α) (U : Subgroup G)

def marks : Finset α := univ.filter fun x => ∃ g ∈ U, ρ g x ≠ x

theorem marked {x : α} : x ∈ marks ρ U ↔ ∃ g ∈ U, ρ g x ≠ x :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem stationary {x : α} (hx : x ∉ marks ρ U) {g : G} (hg : g ∈ U) : ρ g x = x := by
  by_contra h
  exact hx ((marked ρ U).mpr ⟨g,hg,h⟩)

theorem moved (faithful : Function.Injective ρ) {g : G} (hg : g ≠ 1) :
    ∃ y, ρ g y ≠ y := by
  by_contra! h
  apply hg
  apply faithful
  rw [map_one]
  exact Equiv.ext h

theorem forced (acts : ∀ g, P.Iso P (ρ g)) {x : α} (hx : x ∈ marks ρ U)
    (y : α) (hy : y ∉ marks ρ U) : P.mul x y ∈ marks ρ U := by
  obtain ⟨g,hg,ne⟩ := (marked ρ U).mp hx
  refine (marked ρ U).mpr ⟨g,hg,fun e => ne ?_⟩
  rw [acts, stationary ρ U hy hg] at e
  exact (P.right y).injective e

theorem half (faithful : Function.Injective ρ) (acts : ∀ g, P.Iso P (ρ g))
    (nz : ∃ g ∈ U, g ≠ 1) : Fintype.card α ≤ 2 * (marks ρ U).card := by
  obtain ⟨g,hg,ne⟩ := nz
  obtain ⟨x,hx⟩ := moved ρ faithful ne
  exact P.support_half _ x (forced P ρ U acts ((marked ρ U).mpr ⟨g,hg,hx⟩))

theorem three_quarters (faithful : Function.Injective ρ) (acts : ∀ g, P.Iso P (ρ g))
    {x : α} (hx : x ∈ marks ρ U) (ret : ∃ g ∈ U, g ≠ 1 ∧ ρ g x = x) :
    3 * Fintype.card α ≤ 4 * (marks ρ U).card := by
  obtain ⟨g,hg,ne,fix⟩ := ret
  obtain ⟨y,hy⟩ := moved ρ faithful ne
  let F := (marks ρ U)ᶜ
  let A := univ.filter fun z => ρ g z ≠ z
  have cost : Fintype.card α ≤ 2 * A.card := P.moves_half (ρ g) (acts g) y hy
  have apart : Disjoint F (F.image (P.mul x)) := by
    refine disjoint_left.mpr ?_
    intro z hz e
    obtain ⟨t,ht,rfl⟩ := mem_image.mp e
    exact mem_compl.mp hz (forced P ρ U acts hx t (mem_compl.mp ht))
  have both : F ∪ F.image (P.mul x) ⊆ Aᶜ := by
    intro z hz
    refine mem_compl.mpr (fun h => (mem_filter.mp h).2 ?_)
    rcases mem_union.mp hz with h|h
    · exact stationary ρ U (mem_compl.mp h) hg
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    rw [acts,fix,stationary ρ U (mem_compl.mp ht) hg]
  have h := card_le_card both
  rw [card_union_of_disjoint apart,card_image_of_injective _ (P.left x).injective,
    card_compl A,card_compl (marks ρ U)] at h
  have := card_le_univ A
  omega

end QIso.Supplement.TableWeight
