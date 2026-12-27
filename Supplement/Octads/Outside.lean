import Supplement.Octads.Meet

/-!
# Distinguishing two points outside a block

Two blocks through the chosen pair have a prescribed small
common subset inside the original block. Distinctness is
forced by choosing one more point off the first block.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {X : Type u} {r : ℕ}

namespace Octads
variable (S : Octads X r) {A B C T : Set X} {x y : X}
variable [Finite X]

theorem extend (b : B ∈ S.blocks) (t : T.ncard = r + 1) (u : T ⊆ B)
    (m : x ∉ B) (n : y ∉ B) (e : x ≠ y) :
    ∃ C ∈ S.blocks, T ⊆ C ∧ x ∈ C ∧ y ∈ C ∧ (B ∩ C).ncard = r+2 := by
  have p : x ∉ insert y T := fun h => (Set.mem_insert_iff.mp h).elim e (fun k => m (u k))
  have q : (insert x (insert y T)).ncard = r+3 := by
    rw [Set.ncard_insert_of_notMem p,Set.ncard_insert_of_notMem (fun k => n (u k)),t]
  obtain ⟨C,⟨c,l⟩,_⟩ := S.through q
  rw [Set.insert_subset_iff,Set.insert_subset_iff] at l
  exact ⟨C,c,l.2.2,l.1,l.2.1,S.meet b c t (Set.subset_inter u l.2.2) l.1 m⟩

theorem separate (b : B ∈ S.blocks) (m : x ∉ B) (n : y ∉ B) (e : x ≠ y) :
    ∃ C ∈ S.blocks, ∃ D ∈ S.blocks, ∃ R ⊆ B,
      (B ∩ C).ncard = r+2 ∧ (B ∩ D).ncard = r+2 ∧ C ∩ D = insert x (insert y R) := by
  obtain ⟨T,u,t⟩ := Set.exists_subset_card_eq (by rw [S.card b]; omega : r+1 ≤ B.ncard)
  obtain ⟨C,c,_,a,j,h⟩ := S.extend b t u m n e
  obtain ⟨R,p,v⟩ := Set.exists_subset_card_eq (by omega : r ≤ (B ∩ C).ncard)
  have k : ¬ B ⊆ C := by
    intro l
    rw [Set.inter_eq_self_of_subset_left l,S.card b] at h
    omega
  obtain ⟨z,d,f⟩ := Set.not_subset.mp k
  have w : R ⊆ B := p.trans Set.inter_subset_left
  have i : z ∉ R := fun g => f (p g).2
  have l : (insert z R).ncard = r+1 := by rw [Set.ncard_insert_of_notMem i,v]
  obtain ⟨D,o,g,A,J,H⟩ := S.extend b l (Set.insert_subset_iff.mpr ⟨d,w⟩) m n e
  have nd : C ≠ D := fun r => f (r.symm ▸ g (Set.mem_insert _ _))
  refine ⟨C,c,D,o,R,w,h,H,Eq.symm (Set.eq_of_subset_of_ncard_le ?_ ?_)⟩
  · exact Set.insert_subset_iff.mpr ⟨⟨a,A⟩,Set.insert_subset_iff.mpr
      ⟨⟨j,J⟩,Set.subset_inter (p.trans Set.inter_subset_right) (Set.insert_subset_iff.mp g).2⟩⟩
  have q : x ∉ insert y R := fun r => (Set.mem_insert_iff.mp r).elim e (fun k => m (w k))
  rw [Set.ncard_insert_of_notMem q,Set.ncard_insert_of_notMem (fun k => n (w k)),v]
  exact S.intersection c o nd

end Octads

end QIso.Supplement.Witt
