import Supplement.RankOneKernel.Maps

/-!
# One nontrivial group propagates across the diagram
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

open Pin AxisMap

open Finset
variable [Fintype I]

theorem Shape.everywhere (S : Shape P) {q : I → Prop} (h : q S.a)
    (k : ∀ i j, P.Edge i j → q i → q j) (i : I) : q i := by
  let T := univ.filter q
  have m : T = univ := S.connected.2 T (subset_univ _)
    (mem_filter.mpr ⟨mem_univ _,h⟩) fun i hi j hj e =>
      mem_filter.mpr ⟨hj,k i j e (mem_filter.mp hi).2⟩
  have v : i ∈ T := by rw [m]; exact mem_univ _
  exact (mem_filter.mp v).2

theorem Shape.has_edge (S : Shape P) (i : I) : ∃ j, P.Edge i j :=
  S.everywhere (q := fun i => ∃ j, P.Edge i j) ⟨_,S.ab⟩
    (fun _ _ e _ => ⟨_,P.edge_symm e⟩) i

namespace SimpleMaps
variable [Nontrivial G] (D : SimpleMaps P K G) (S : Shape P)
include S

theorem nonzero (i : I) : X (D.j i) ≠ ⊥ := by
  have h : X (D.j S.a) ≠ ⊥ := by
    intro e
    have m := S.everywhere (q := fun i => X (D.j i) = ⊥) e (fun _ _ b => D.zero b)
    apply bot_ne_top (α := Subgroup G)
    apply D.span ⊥ (fun i => (m i).le)
    intro j
    rw [←D.opposite,m j]
    exact (Subgroup.map_bot _).le
  exact S.everywhere (q := fun i => X (D.j i) ≠ ⊥) h
    (fun _ _ b k u => k (D.zero (P.edge_symm b) u)) i

theorem faithful (i : I) : Function.Injective (D.j i) := by
  obtain ⟨j,e⟩ := S.has_edge i
  exact (D.neighbor e (D.nonzero S j)).faithful

end SimpleMaps

end QIso.Supplement.SimplyLaced
