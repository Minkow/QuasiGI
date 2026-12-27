import Supplement.RootProjection.Nonlinear
import Supplement.RootProjection.Remainder
import Supplement.OctagonWeights.Line

/-!
# Elimination of an unwanted commutator coordinate

Project the cocycle to an additive factor. The right argument
acts trivially on that factor. Equivariance would contradict
nonadditivity of the Suzuki weight on any nonzero image.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Suzuki
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F}
variable {N : Subgroup G} {L V : Line F G} {x : G}

/-- The torus fixes the left argument and preserves the remaining subgroup. -/
def Mismatch (S : Twist F) (σ : F ≃+* F) (x : G) (V L : Line F G)
    (N : Subgroup G) : Prop :=
  ∀ b : Fˣ, ∃ g : G, MulAut.conj g x = x ∧
    (∀ t, MulAut.conj g (V.X t) = V.X (↑(rho S b)*t)) ∧
    (∀ t, MulAut.conj g (L.X t) = L.X (σ b*t)) ∧
    ∀ n ∈ N, MulAut.conj g n ∈ N

theorem eliminate [Finite F] {σ : F ≃+* F}
    (m : Mismatch S σ x V L N)
    (d : L.pos ⊓ N = ⊥) (l : L.pos ≤ N.normalizer) (r : V.pos ≤ N.normalizer)
    (k : ⁅V.pos,L.pos⁆ ≤ N)
    (h : ∀ t, ∃ s, Leading N (L.X s) ⁅x,V.X t⁆) (t : F) :
    ⁅x,V.X t⁆ ∈ N := by
  choose f p using h
  have a (u v : F) : f (u+v) = f u + f v := by
    apply L.faithful
    apply Leading.unique d (L.mem _) (L.mem _) (p _)
    rw [V.plus,cocycle,L.plus]
    exact Leading.mul (l (L.mem _)) (p u) (Leading.fixed
      (r (V.mem _)) (l (L.mem _)) (commutator_le.mp k _ (V.mem u) _ (L.mem _)) (p v))
  have e (b : Fˣ) (u : F) : f (↑(rho S b)*u) = σ b * f u := by
    obtain ⟨g,z,i,j,n⟩ := m b
    have w := (p u).image n
    rw [map_commutatorElement,z,i,j] at w
    exact L.faithful (Leading.unique d (L.mem _) (L.mem _) (p _) w)
  obtain ⟨y,n,b⟩ := p t
  rw [erase_map S σ f a e,Line.zero,one_mul] at b
  rwa [←b]

end QIso.Supplement.Octagon
