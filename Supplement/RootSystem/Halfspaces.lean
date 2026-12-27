import Supplement.RootSystem.Common
import Supplement.RootSystem.Signs

/-!
# A family of separating subgroups from reflection words

Pull the positive group back along the word. Every pair is
sent to an ordered or a reversed pair. The intersection
argument therefore works for any of these conjugates.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.RootSystem
open Hexagon Subgroup SimplyLaced Panels
universe u v w
variable {I : Type u} {R : Type w} {K : I → Type v} [∀ i, Field (K i)]
  {G : Type v} [Group G] {P : Frame I K G}

namespace Chart
variable (D : Chart P R)
theorem pull_le {A B : Subgroup G} {g : G} :
    A ≤ move g⁻¹ B ↔ move g A ≤ B := by
  constructor
  · intro h
    have b := move_le g h
    rwa [←move_mul,mul_inv_cancel,move_one] at b
  intro h
  have b := move_le g⁻¹ h
  rwa [move_inv] at b

variable [Fintype R] {V : Subgroup G} (d : D.U ⊓ V = ⊥) (z : ∀ x, D.Z x ≤ V)
include d z

theorem side (l : List I) : D.Separates (move (word P l)⁻¹ D.U) := by
  refine ⟨move (word P l)⁻¹ V,?_,?_⟩
  · unfold move
    rw [←aut_inf,d,Subgroup.smul_bot]
  intro x
  rw [pull_le,pull_le]
  obtain ⟨π,h⟩ := D.permutes l
  rcases h x with ⟨a,_⟩|⟨a,_⟩
  · exact Or.inl (a.le.trans (D.root _))
  exact Or.inr (a.le.trans (z _))

theorem retains (l : List I) {H B : Subgroup G} (b : B ≤ D.hull H)
    (k : move (word P l) H ≤ D.U) : move (word P l) B ≤ D.U :=
  pull_le.mp (b.trans (D.hull_le (D.side d z l) (pull_le.mpr k)))

theorem product (l : List I) {A B M : Subgroup G} (m : M ≤ D.hull ⁅A,B⁆)
    (a : move (word P l) A ≤ D.U) (b : move (word P l) B ≤ D.U) :
    move (word P l) M ≤ D.U := by
  apply D.retains d z l m
  rw [StringLaw.conjugate]
  apply commutator_le.mpr
  intro x h y k
  exact mul_mem (mul_mem (mul_mem (a h) (b k)) (inv_mem (a h))) (inv_mem (b k))

end Chart

end QIso.Supplement.RootSystem
