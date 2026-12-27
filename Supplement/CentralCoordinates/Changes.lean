import Supplement.CentralCoordinates.Arrays

/-!
# Local conjugations on the generating parameters

A linear shear changes one positive and one negative coordinate.
A quadratic shear changes a single coordinate and contributes a
central correction. The reverse quadratic shear is only needed
at parameter one.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.CentralCoordinates
open Subgroup Multiplicative QuadraticLabels
universe u v w
variable {G F : Type v} [Group G] [Field F] {I : Type u}

namespace Array
variable (D : Array I F G)

structure Transfer (i j : I) (a : F) (g : G) : Prop where
  z : ∀ u, MulAut.conj g (root D.z u) = root D.z u
  y : ∀ u, MulAut.conj g (root (D.y i) u) = root (D.y i) u * root (D.y j) (a*u)
  x : ∀ u, MulAut.conj g (root (D.x j) u) = root (D.x j) u * root (D.x i) (a*u)
  otherY : ∀ k, k ≠ i → ∀ u, MulAut.conj g (root (D.y k) u) = root (D.y k) u
  otherX : ∀ k, k ≠ j → ∀ u, MulAut.conj g (root (D.x k) u) = root (D.x k) u

structure Twist (i : I) (a : F) (g : G) : Prop where
  z : ∀ u, MulAut.conj g (root D.z u) = root D.z u
  y : ∀ k u, MulAut.conj g (root (D.y k) u) = root (D.y k) u
  x : ∀ u, MulAut.conj g (root (D.x i) u) =
    root (D.x i) u * root (D.y i) (a*u) * root D.z (a*u^2)
  otherX : ∀ k, k ≠ i → ∀ u, MulAut.conj g (root (D.x k) u) = root (D.x k) u

def flip : Array I F G := ⟨D.z,D.x,D.y⟩

theorem flip_entries : D.flip.entries = D.entries := by
  ext g
  simp only [entries,flip,Set.mem_union,Set.mem_setOf_eq]
  exact or_congr Iff.rfl (exists_congr fun _ => exists_congr fun _ => or_comm)

structure Moves : Prop where
  scale : ∀ a : Fˣ, ∃ g, (∀ x ∈ D.entries, MulAut.conj g x ∈ D.entries) ∧
    ∀ u, MulAut.conj g (root D.z u) = root D.z (a*u)
  transfer : ∀ i j, i ≠ j → ∀ t, ∃ g, D.Transfer i j t g
  twist : ∀ i t, ∃ g, D.Twist i t g
  reverse : ∀ i, ∃ g, D.flip.Twist i 1 g

variable {D} [CharP F 2] {i j : I} {a : F} {g : G}

theorem Transfer.preserves (h : D.Transfer i j a g) (b : D.Abelian) :
    (D.block b).Preserves g := by
  apply Array.preserves
  · intro t
    rw [h.z]
    exact subset_closure (D.z_mem t)
  · intro k t
    by_cases e : k = i
    · rw [e,h.y]
      exact (D.block b).group.mul_mem (subset_closure (D.y_mem _ _)) (subset_closure (D.y_mem _ _))
    rw [h.otherY _ e]
    exact subset_closure (D.y_mem _ _)
  intro k t
  by_cases e : k = j
  · rw [e,h.x]
    exact (D.block b).group.mul_mem (subset_closure (D.x_mem _ _)) (subset_closure (D.x_mem _ _))
  rw [h.otherX _ e]
  exact subset_closure (D.x_mem _ _)

theorem Twist.preserves (h : D.Twist i a g) (b : D.Abelian) :
    (D.block b).Preserves g := by
  apply Array.preserves
  · intro t
    rw [h.z]
    exact subset_closure (D.z_mem t)
  · intro k t
    rw [h.y]
    exact subset_closure (D.y_mem _ _)
  intro k t
  by_cases e : k = i
  · rw [e,h.x]
    exact (D.block b).group.mul_mem ((D.block b).group.mul_mem (subset_closure (D.x_mem _ _)) (subset_closure (D.y_mem _ _)))
      (subset_closure (D.z_mem _))
  rw [h.otherX _ e]
  exact subset_closure (D.x_mem _ _)

theorem Twist.flip_preserves (h : D.flip.Twist i a g) (b : D.Abelian) :
    (D.block b).Preserves g := by
  have bf : D.flip.Abelian := by unfold Abelian; rw [flip_entries]; exact b
  change ∀ x ∈ D.entries, MulAut.conj g x ∈ closure D.entries
  rw [←D.flip_entries]
  exact h.preserves bf

end Array

end QIso.Supplement.CentralCoordinates
