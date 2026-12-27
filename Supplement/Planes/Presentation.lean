import Supplement.Planes.Axis
import Supplement.RankOneKernel.Equivalence

/-!
# A presentation by the images of neighboring SL(3) groups

The four labels on each edge are specified only as subgroups.
In particular, they need not come with embeddings, compatible
parameters or chosen rank-one generators.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

open A2 AxisMap

structure Planes (P : Form I) (K G : Type v) [Field K] [Group G] where
  obtuse : P.Obtuse
  V : I → Bool → Subgroup G
  span : ∀ H : Subgroup G, (∀ i, V i true ≤ H) → (∀ i, V i false ≤ H) → H = ⊤
  apart : ∀ i j, P.B (simple i) (simple j) = 0 → ∀ b c, ⁅V i b,V j c⁆ = ⊥
  near : ∀ i j, P.Edge i j → A2.Pair K (V i) (V j)

namespace Planes
variable [Fintype I] (D : Planes P K G) (S : Shape P)

include S in
theorem at_vertex (i : I) : ∃ h : SL(2,K) →* G, ∀ b, U h b = D.V i b := by
  obtain ⟨j,k⟩ := S.has_edge i
  exact (D.near i j k).vertex

def j (i : I) := Classical.choose (D.at_vertex S i)

theorem image (i : I) (b : Bool) : U (D.j S i) b = D.V i b :=
  Classical.choose_spec (D.at_vertex S i) b

def maps : SimpleMaps P K G where
  obtuse := D.obtuse
  j := D.j S
  span := by
    intro H x y
    apply D.span
    · exact fun i => (D.image S i true).ge.trans (x i)
    exact fun i => (D.image S i false).ge.trans (y i)
  cross := by
    intro i k n
    unfold X Y
    rw [image,image]
    rcases P.entries D.obtuse n with e|e
    · exact ((D.near i k e).test true).cross
    exact D.apart _ _ e _ _
  remote := by
    intro i k e b
    rw [image,image]
    exact D.apart _ _ e _ _
  same := by
    intro i k e b
    rw [image,image]
    exact ((D.near i k e).test b).same
  reverse := by
    intro i k e b
    rw [image,image,image]
    exact ((D.near i k e).test b).reverse

theorem injective [Nontrivial G] (i : I) : Function.Injective (D.j S i) :=
  (D.maps S).faithful S i

end Planes

end QIso.Supplement.SimplyLaced
