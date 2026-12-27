import Supplement.RankOneKernel.Faithful
import Supplement.Amalgam.Data
import Supplement.Lattice.Branch

/-!
# A presentation by rank-one homomorphisms

These maps need not be supplied as embeddings. The conditions
involve only the images of the upper and lower unitriangular
groups, the off-diagonal entries of the diagram and generation.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

open Pin AxisMap

structure SimpleMaps (P : Form I) (K G : Type v) [Field K] [Group G] where
  obtuse : P.Obtuse
  j : I → SL(2,K) →* G
  span : ∀ H : Subgroup G, (∀ i, X (j i) ≤ H) → (∀ i, Y (j i) ≤ H) → H = ⊤
  cross : ∀ i k, i ≠ k → ⁅Y (j i),X (j k)⁆ = ⊥
  remote : ∀ i k, P.B (simple i) (simple k) = 0 → ∀ b,
    ⁅U (j i) b,U (j k) b⁆ = ⊥
  same : ∀ i k, P.Edge i k → ∀ b,
    ⁅U (j i) b,⁅U (j i) b,U (j k) b⁆⁆ = ⊥
  reverse : ∀ i k, P.Edge i k → ∀ b,
    ⁅U (j i) (!b),⁅U (j i) b,U (j k) b⁆⁆ = U (j k) b

namespace SimpleMaps
variable (D : SimpleMaps P K G) {i k : I}

theorem zero (e : P.Edge i k) (u : X (D.j i) = ⊥) : X (D.j k) = ⊥ := by
  have h : ⁅Y (D.j i),⁅X (D.j i),X (D.j k)⁆⁆ = X (D.j k) := D.reverse _ _ e true
  rw [←h,u,commutator_bot_left,commutator_bot_right]

theorem opposite (i : I) : move (s (D.j i)) (X (D.j i)) = Y (D.j i) := by
  simpa only [turn_one] using swap (D.j i) true 1

theorem neighbor (e : P.Edge i k) (n : X (D.j k) ≠ ⊥) : Neighbor (D.j i) (D.j k) where
  nonzero := n
  cross := D.cross i k (P.edge_ne e)
  first := D.same _ _ e true
  second := by
    rw [C,commutator_comm (X (D.j i))]
    exact D.same _ _ (P.edge_symm e) true
  back := D.reverse _ _ e true

end SimpleMaps

end QIso.Supplement.SimplyLaced
