import Supplement.Octads.Outside

/-!
# The pointwise block stabilizer is free on the complement

Fixing a block pointwise and one extra point stabilizes every
block meeting the first in strength minus one points and
containing the extra point. Pairs outside are then distinguished
by intersections.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} {r : ℕ} [MulAction G X] {S : Octads X r}

def Preserves (G : Type v) [Group G] [MulAction G X] (S : Octads X r) : Prop :=
  ∀ (g : G) {B}, B ∈ S.blocks → g • B ∈ S.blocks

namespace Preserves
variable (d : Preserves G S) {A B C T : Set X} {x y : X} {g : G}
include d

theorem stabilizes (b : B ∈ S.blocks) (a : A.ncard = r+3)
    (u : A ⊆ B) (w : ∀ x ∈ A, g • x ∈ B) : g • B = B := by
  have t : (g • A).ncard = r+3 := (Set.ncard_smul_set _ _).trans a
  apply S.agree (d g b) b t
  · rintro _ ⟨x,h,rfl⟩
    exact Set.mem_smul_set.mpr ⟨x,u h,rfl⟩
  rintro _ ⟨x,h,rfl⟩
  exact w x h

variable [Finite X]

theorem keeps_block (c : C ∈ S.blocks) (a : (B ∩ C).ncard = r+2)
    (m : x ∉ B) (u : x ∈ C) (s : ∀ z ∈ B, g • z = z) (p : g • x = x) :
    g • C = C := by
  have t : (insert x (B ∩ C)).ncard = r+3 := by
    rw [Set.ncard_insert_of_notMem (fun e => m e.1),a]
  apply d.stabilizes c t (Set.insert_subset_iff.mpr ⟨u,Set.inter_subset_right⟩)
  rintro z (rfl|h)
  · exact p.symm ▸ u
  rw [s z h.1]
  exact h.2

theorem free [FaithfulSMul G X] (b : B ∈ S.blocks) (m : x ∉ B)
    (s : ∀ z ∈ B, g • z = z) (p : g • x = x) : g = 1 := by
  apply eq_of_smul_eq_smul (α := X)
  intro y
  rw [one_smul]
  by_cases h : y ∈ B
  · exact s y h
  by_cases e : x = y
  · exact e ▸ p
  obtain ⟨C,c,D,l,R,v,a,t,j⟩ := S.separate b m h e
  have u : x ∈ C ∩ D := by rw [j]; simp
  have w : y ∈ C ∩ D := by rw [j]; simp
  have z : g • y ∈ C ∩ D := by
    rw [←d.keeps_block c a m u.1 s p,←d.keeps_block l t m u.2 s p]
    exact ⟨Set.mem_smul_set.mpr ⟨y,w.1,rfl⟩,Set.mem_smul_set.mpr ⟨y,w.2,rfl⟩⟩
  rw [j,Set.mem_insert_iff,Set.mem_insert_iff] at z
  rcases z with q|q|q
  · exact (e ((MulAction.injective g) (p.trans q.symm))).elim
  · exact q
  have f := (MulAction.injective g) (s _ (v q))
  exact f

end Preserves

end QIso.Supplement.Witt
