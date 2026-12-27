import Supplement.CentralCoordinates.Changes

/-!
# Reading a chosen coordinate by two conjugations

The two linear changes cancel the source parameter. For the
quadratic changes the central terms contributed in the two
directions coincide, and their product is the identity.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.CentralCoordinates
open Subgroup Multiplicative QuadraticLabels
universe u v w
variable {G F : Type v} [Group G] [Field F] {I : Type u}

namespace Block
variable {B : Block G} {g h : G}

theorem Preserves.mul (p : B.Preserves g) (q : B.Preserves h) : B.Preserves (g*h) := by
  intro x k
  rw [map_mul]
  exact p.closed (q _ k)

end Block

namespace Array
variable {D : Array I F G} [CharP F 2] (m : D.Moves) (b : D.Abelian)
include m

theorem Moves.readY {i j : I} (n : i ≠ j) :
    ∃ g, (D.block b).Preserves g ∧ (∀ u, MulAut.conj g (root D.z u) = root D.z u) ∧
      ∀ u, MulAut.conj g (root (D.y i) u) = root (D.y j) u := by
  obtain ⟨g,a⟩ := m.transfer i j n 1
  obtain ⟨h,c⟩ := m.transfer j i n.symm 1
  refine ⟨_,(c.preserves b).mul (a.preserves b),?_,?_⟩
  · intro u
    rw [map_mul,MulAut.mul_apply,a.z,c.z]
  intro u
  have e := b _ (D.y_mem i u) _ (D.y_mem j u)
  rw [map_mul,MulAut.mul_apply,a.y,one_mul,map_mul,c.y,one_mul,c.otherY _ n,
    ←mul_assoc,e,mul_assoc,binary,mul_one]

theorem Moves.readOther (i : I) :
    ∃ g, (D.block b).Preserves g ∧ (∀ u, MulAut.conj g (root D.z u) = root D.z u) ∧
      ∀ u, MulAut.conj g (root (D.y i) u) = root (D.x i) u := by
  obtain ⟨g,a⟩ := m.reverse i
  obtain ⟨h,c⟩ := m.twist i 1
  refine ⟨_,(c.preserves b).mul (a.flip_preserves b),?_,?_⟩
  · intro u
    have s : MulAut.conj g (root D.z u) = root D.z u := a.z u
    rw [map_mul,MulAut.mul_apply,s,c.z]
  intro u
  have e := b _ (D.y_mem i u) _ (D.x_mem i u)
  have k : MulAut.conj g (root (D.y i) u) =
      root (D.y i) u * root (D.x i) (1*u) * root D.z (1*u^2) := a.x u
  rw [map_mul,MulAut.mul_apply,k,one_mul,one_mul,map_mul,map_mul,c.y,c.x,c.z,
    one_mul,one_mul]
  simp only [mul_assoc,binary,mul_one]
  rw [←mul_assoc,e,mul_assoc,binary,mul_one]

theorem Moves.readX {i j : I} (n : i ≠ j) :
    ∃ g, (D.block b).Preserves g ∧ (∀ u, MulAut.conj g (root D.z u) = root D.z u) ∧
      ∀ u, MulAut.conj g (root (D.y i) u) = root (D.x j) u := by
  obtain ⟨g,h,z,k⟩ := m.readY b n
  obtain ⟨g',h',z',k'⟩ := m.readOther b j
  exact ⟨_,h'.mul h,fun u => by rw [map_mul,MulAut.mul_apply,z,z'],
    fun u => by rw [map_mul,MulAut.mul_apply,k,k']⟩

end Array

end QIso.Supplement.CentralCoordinates
