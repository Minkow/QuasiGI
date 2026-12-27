import Supplement.Octads.Pencil

/-!
# A common set of strength minus two forces one more point

The five points of one block off the common set are sent to
distinct members of the pencil through one outside point.
The second block must occur in the image.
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

theorem extra (b : B ∈ S.blocks) (c : C ∈ S.blocks)
    (t : T.ncard = r + 1) (u : T ⊆ B ∩ C) (w : x ∈ C) (v : x ∉ B) :
    ∃ y ∈ B ∩ C, y ∉ T := by
  let A := insert x T
  have s : T ⊆ B := u.trans Set.inter_subset_left
  have a : A.ncard = r+2 := by
    rw [show A = insert x T from rfl,Set.ncard_insert_of_notMem (fun e => v (s e)),t]
  have h (y : ↥(B \ T)) : y.val ∉ A := by
    rintro (e|e)
    · exact v (e ▸ y.property.1)
    exact y.property.2 e
  choose f l using fun y : ↥(B \ T) => S.line a (h y)
  have inj : Function.Injective f := by
    intro y z e
    by_contra n
    have m : y.val ≠ z.val := fun g => n (Subtype.ext g)
    have p : (insert y.val (insert z.val T)).ncard = r+3 := by
      rw [Set.ncard_insert_of_notMem (by
        rw [Set.mem_insert_iff]; exact not_or.mpr ⟨m,y.property.2⟩),
        Set.ncard_insert_of_notMem z.property.2,t]
    have j := (f y).property.2
    have d := S.agree b (f y).property.1 p
      (Set.insert_subset_iff.mpr ⟨y.property.1,Set.insert_subset_iff.mpr ⟨z.property.1,s⟩⟩)
      (Set.insert_subset_iff.mpr ⟨l y,Set.insert_subset_iff.mpr
        ⟨by rw [e]; exact l z,(Set.insert_subset_iff.mp j).2⟩⟩)
    exact v (by rw [d]; exact (Set.insert_subset_iff.mp j).1)
  have full : Set.range f = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [Set.ncard_univ,Set.ncard_range_of_injective inj,Nat.card_coe_set_eq (B \ T),
      Set.ncard_diff s,S.card b,t]
    exact (S.pencil_bound a).trans (by omega)
  let D : S.pencil A := ⟨C,c,Set.insert_subset_iff.mpr ⟨w,u.trans Set.inter_subset_right⟩⟩
  obtain ⟨y,e⟩ := show D ∈ Set.range f by rw [full]; trivial
  exact ⟨y.val,⟨y.property.1,show y.val ∈ D.val by rw [←e]; exact l y⟩,y.property.2⟩

theorem meet (b : B ∈ S.blocks) (c : C ∈ S.blocks)
    (t : T.ncard = r + 1) (u : T ⊆ B ∩ C) (w : x ∈ C) (v : x ∉ B) :
    (B ∩ C).ncard = r + 2 := by
  obtain ⟨y,h,p⟩ := S.extra b c t u w v
  have l := Set.ncard_le_ncard (Set.insert_subset_iff.mpr ⟨h,u⟩)
  rw [Set.ncard_insert_of_notMem p,t] at l
  exact (S.intersection b c (fun e => v (e.symm ▸ w))).antisymm l

end Octads

end QIso.Supplement.Witt
