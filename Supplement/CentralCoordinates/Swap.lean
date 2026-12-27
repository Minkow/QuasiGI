import Supplement.CentralCoordinates.Permutation

/-!
# Interchanging just one pair

A single exchange converts a forward twist into a reverse
twist. The other pairs must be fixed in both signs.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.CentralCoordinates
open Equiv
universe u v

namespace Array
variable {I : Type u} {G F : Type v} [Field F] [Group G] {D : Array I F G}
    {σ τ : Perm I} {g h : G} {a : F} {i j : I}

structure Exchanges (D : Array I F G) (i : I) (g : G) : Prop where
  z : ∀ u, MulAut.conj g (root D.z u) = root D.z u
  y : ∀ u, MulAut.conj g (root (D.y i) u) = root (D.x i) u
  x : ∀ u, MulAut.conj g (root (D.x i) u) = root (D.y i) u
  otherY : ∀ k, k ≠ i → ∀ u, MulAut.conj g (root (D.y k) u) = root (D.y k) u
  otherX : ∀ k, k ≠ i → ∀ u, MulAut.conj g (root (D.x k) u) = root (D.x k) u

theorem Exchanges.reverse (e : D.Exchanges i g) (t : D.Twist i a h) :
    D.flip.Twist i a (MulAut.conj g h) := by
  constructor
  · intro u
    change MulAut.conj _ (root D.z u) = root D.z u
    rw [Carries.image (e.z _),t.z,e.z]
  · intro k u
    change MulAut.conj _ (root (D.x k) u) = root (D.x k) u
    by_cases n : k = i
    · subst k
      rw [Carries.image (e.y _),t.y,e.y]
    rw [Carries.image (e.otherX k n _),t.otherX k n,e.otherX k n]
  · intro u
    change MulAut.conj _ (root (D.y i) u) =
      root (D.y i) u * root (D.x i) (a*u) * root D.z (a*u^2)
    rw [Carries.image (e.x _),t.x,map_mul,map_mul,e.x,e.y,e.z]
  intro k n u
  change MulAut.conj _ (root (D.y k) u) = root (D.y k) u
  rw [Carries.image (e.otherY k n _),t.y,e.otherY k n]

end Array

end QIso.Supplement.CentralCoordinates
