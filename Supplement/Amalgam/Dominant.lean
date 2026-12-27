import Supplement.Lattice.Height
import Supplement.Lattice.Word

/-!
# Simultaneously making a pair of roots positive

Maximize the height of the sum in its finite orbit. Each
summand pairs positively with the sum whenever the roots
are not opposite.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SimplyLaced
open Finset
universe u
variable {I : Type u}

namespace Form
variable (P : Form I) [Fintype I] {x y : Vector I}

theorem ht_reflect (i : I) (x : Vector I) :
    ht (P.reflect i x) = ht x - P.B (simple i) x := by
  rw [reflect_def,ht_sub]
  simp [ht,simple]

private theorem top_pair (r : P.Root x) (t : P.Root y) :
    ∃ l : List I, ∀ w, ht (P.word w x) + ht (P.word w y) ≤
      ht (P.word l x) + ht (P.word l y) := by
  let R := {z // P.Root z}
  let f (w : List I) : R × R := (⟨_,P.word_root w r⟩,⟨_,P.word_root w t⟩)
  let h (a : R × R) := ht a.1.val + ht a.2.val
  obtain ⟨_,⟨l,rfl⟩,m⟩ :=
    Set.exists_max_image (Set.range f) h (Set.toFinite _) ⟨_,[],rfl⟩
  exact ⟨l,fun w => m (f w) ⟨w,rfl⟩⟩

theorem faces_up (o : P.Obtuse) (r : P.Root x) (u : 0 < P.B x y)
    (e : ∀ i, 0 ≤ P.B (simple i) y) : P.Pos x := by
  rcases P.sign o r with h|h
  · exact ⟨r,h⟩
  rw [P.left_expand] at u
  exact (u.not_ge (sum_nonpos (fun i _ => mul_nonpos_of_nonpos_of_nonneg (h i) (e i)))).elim

theorem joint_positive (o : P.Obtuse) (r : P.Root x) (t : P.Root y) (k : -1 ≤ P.B x y) :
    ∃ l, P.Pos (P.word l x) ∧ P.Pos (P.word l y) := by
  obtain ⟨l,m⟩ := P.top_pair r t
  have e (i : I) : 0 ≤ P.B (simple i) (P.word l x + P.word l y) := by
    have h := m (i::l)
    rw [word_cons,word_cons,ht_reflect,ht_reflect] at h
    rw [map_add]
    omega
  have a := P.word_root l r
  have b := P.word_root l t
  refine ⟨l,P.faces_up o a ?_ e,P.faces_up o b ?_ e⟩
  · rw [map_add,show P.B (P.word l x) (P.word l x) = 2 from a,P.word_pair]
    omega
  rw [map_add,P.symm (P.word l y) (P.word l x),P.word_pair,
    show P.B (P.word l y) (P.word l y) = 2 from b]
  omega

end Form

end QIso.Supplement.SimplyLaced
