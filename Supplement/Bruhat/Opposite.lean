import Supplement.Bruhat.Remove

/-!
# The two extremal positive systems

Choose a word interchanging the signs. Its square fixes the root
labels. Its action sends the simple positive groups bijectively
to the simple negative groups.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

namespace LocalData
variable (D : LocalData P K G)

variable [Fintype I] {l : List I} (w : P.Opposes l)

abbrev V (l : List I) := move (D.n l) D.U

include w

theorem exchange [Finite G] : move (D.n l) (D.V l) = D.U := by
  apply eq_of_le_of_card_ge _ (by rw [move_card,V,move_card])
  rw [V,←move_mul]
  apply D.move_block
  intro x m
  have e := (P.mem_positiveRoots.mp m).1
  rw [move_mul,D.rotate l e,D.rotate l (P.word_root _ e),w.square D.obtuse]
  exact D.in_block m

theorem flip : ∃ f : Equiv.Perm I, ∀ i, move (D.n l) (D.R i).pos = (D.R (f i)).negRoot := by
  obtain ⟨f,e⟩ := w.flip D.obtuse
  refine ⟨f,fun i => ?_⟩
  change move (D.n l) (D.frame.pos i) = D.frame.neg _
  rw [←D.pos,D.rotate l (P.root i),e,D.neg]

theorem negative (i : I) : (D.R i).negRoot ≤ D.V l := by
  obtain ⟨f,e⟩ := D.flip w
  obtain ⟨j,rfl⟩ := f.surjective i
  rw [←e]
  exact move_le _ (D.positive j)

abbrev intersection (l : List I) := D.U ⊓ D.V l

theorem invariant [Finite G] : D.n l ∈ (D.intersection l).normalizer := by
  apply move_iff.mp
  rw [intersection,move,aut_inf]
  change D.V l ⊓ move (D.n l) (D.V l) = _
  rw [D.exchange w,inf_comm]

end LocalData

end QIso.Supplement.SimplyLaced
