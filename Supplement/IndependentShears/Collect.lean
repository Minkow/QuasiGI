import Supplement.IndependentShears.Block

/-!
# Independent corrections on the label coordinates

Each conjugation is checked before it is composed with the
others. Centrality of the correction on the label group is
sufficient for this step.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.IndependentShears
open Subgroup CentralCoordinates QuadraticLabels Amplification Multiplicative
universe u v w

variable {I : Type u} {F G : Type v} [Field F] [Group G]

namespace Family
variable (D : Family I F G) [CharP F 2]

omit [CharP F 2] in
theorem diagonal (i : I) (t u : F) :
    MulAut.conj (D.x i t) (root (D.y i) u) =
      root (D.y i) u * root D.z (t*u) := by
  rw [←(D.zy _ _ _).eq,←D.pair,commutatorElement_def,inv_mul_cancel_right]
  rfl

theorem single (i : I) (t : F) :
    ∃ f, Single D.block.includeMap D.L D.L (fun _ => D.L) D.Y i f ∧
      ∀ u, f (D.Y i u) = D.Y i u + D.L (t*u) := by
  have p : D.block.Preserves (D.x i t) := by
    apply D.preserves
    · intro u
      rw [MulAut.conj_apply,(D.xz i t u).mul_inv_cancel]
      exact D.center.property _
    intro j u
    by_cases e : j = i
    · subst j
      rw [D.diagonal]
      exact D.block.group.mul_mem ((D.row i).property _) (D.center.property _)
    rw [MulAut.conj_apply,(D.away i t j e u).mul_inv_cancel]
    exact (D.row j).property _
  have l : ∀ u, Block.linear p (D.L u) = D.L u :=
    Block.fix p (l := D.center) (fun u => (D.xz i t u).mul_inv_cancel)
  refine ⟨Block.linear p,⟨⟨l,l,fun _ => l⟩,Block.acts p,?_⟩,?_⟩
  · exact fun j e => Block.fix p (l := D.row j) (fun u => (D.away i t j e u).mul_inv_cancel)
  intro u
  apply D.block.faithful
  rw [Block.point_add]
  exact D.diagonal i t u

theorem shears [Finite I] (t : I → F) :
    ∃ f, Acts D.block.includeMap f ∧ (∀ u, f (D.L u) = D.L u) ∧
      ∀ i u, f (D.Y i u) = D.Y i u + D.L (t i*u) := by
  obtain ⟨g,m,h,e⟩ := simultaneous (fun i u => D.L (t i*u))
    (fun _ h _ _ => h.line _) (fun i => D.single i (t i))
  exact ⟨g,m,h.line,e⟩

end Family

end QIso.Supplement.IndependentShears
