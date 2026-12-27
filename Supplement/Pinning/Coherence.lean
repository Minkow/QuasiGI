import Supplement.Pinning.Scalar

/-!
# One compatible parametrization on the diagram

Every nonempty induced subgraph has a leaf by positive
definiteness. A leaf has at most one prescription to meet.
Reciprocity supplies the reverse prescription.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

namespace LocalData
variable (D : LocalData P K G)

open Finset
variable [Fintype I] [Finite K]

def Coherent (η : I → K ≃+* K) : Prop :=
  ∀ i j, ∀ e : P.Edge i j, ∀ t, D.edgeEquiv e (η i t) = η j t

private theorem leaf (S : Finset I) (i : I) (η : I → K ≃+* K)
    (m : ∀ j ∈ S, ∀ k ∈ S, P.Edge i j → P.Edge i k → j = k) :
    ∃ f : K ≃+* K, ∀ j ∈ S, ∀ e : P.Edge i j, ∀ t, D.edgeEquiv e (f t) = η j t := by
  by_cases h : ∃ j ∈ S, P.Edge i j
  · obtain ⟨j,a,e⟩ := h
    refine ⟨(η j).trans (D.edgeEquiv (P.edge_symm e)),?_⟩
    intro k b r t
    obtain rfl := m j a k b e r
    exact D.inverse_edge (P.edge_symm e) (η j t)
  exact ⟨RingEquiv.refl _,fun j b r => (h ⟨j,b,r⟩).elim⟩

private theorem cohere_on (S : Finset I) :
    ∃ η : I → K ≃+* K, ∀ i ∈ S, ∀ j ∈ S, ∀ e : P.Edge i j, ∀ t,
      D.edgeEquiv e (η i t) = η j t := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases v : S.Nonempty
    · obtain ⟨i,m,r⟩ := P.peel_graph D.obtuse (↑S : Set I) v
      obtain ⟨η,a⟩ := ih (S.erase i) (erase_ssubset m)
      obtain ⟨f,h⟩ := D.leaf S i η r
      refine ⟨fun j => if j = i then f else η j,?_⟩
      intro j b k c e t
      dsimp only
      by_cases p : j = i
      · subst j
        rw [if_pos rfl,if_neg (P.edge_ne e).symm,h k c e]
      by_cases q : k = i
      · subst k
        rw [if_neg p,if_pos rfl,←h j b (P.edge_symm e) t,D.inverse_edge (P.edge_symm e)]
      rw [if_neg p,if_neg q]
      exact a j (mem_erase.mpr ⟨p,b⟩) k (mem_erase.mpr ⟨q,c⟩) e t
    exact ⟨fun _ => RingEquiv.refl _,fun i b => (v ⟨i,b⟩).elim⟩

theorem coherent : ∃ η, D.Coherent η := by
  obtain ⟨η,h⟩ := D.cohere_on univ
  exact ⟨η,fun i j => h i (mem_univ _) j (mem_univ _)⟩

end LocalData

end QIso.Supplement.SimplyLaced
