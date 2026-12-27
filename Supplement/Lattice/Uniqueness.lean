import Supplement.Lattice.Inversions
import Supplement.Lattice.Sums

/-!
# A word is determined by its inversions

The quotient of two words with the same inversion set preserves
all the positive roots. The crossing deletion argument then
identifies their actions on the whole lattice.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SimplyLaced
open Finset
universe u v
variable {I : Type u}

namespace Form
variable (P : Form I)

variable [Fintype I] {l t : List I}

theorem agree (o : P.Obtuse) (h : P.invs l = P.invs t) {x : Vector I}
    (r : P.Root x) (a : P.Pos (P.word l x)) : P.Pos (P.word t x) := by
  rcases r.signs o with e|e
  · refine ((P.word_root t r).signs o).resolve_right ?_
    intro b
    have f := (P.mem_invs (l := t) (x := x)).mpr ⟨e,b⟩
    rw [←h] at f
    exact a.exclusive (P.mem_invs.mp f).2
  have g : -x ∈ P.invs l := P.mem_invs.mpr ⟨e,by rw [map_neg,neg_neg]; exact a⟩
  rw [h,mem_invs,map_neg,neg_neg] at g
  exact g.2

theorem unique_word (o : P.Obtuse) (h : P.invs l = P.invs t) : P.word l = P.word t := by
  have z : ∀ x, P.Pos x → P.Pos (P.word (t++l.reverse) x) := by
    intro x e
    rw [word_append]
    exact P.agree o h (P.word_root _ e.1) (by rw [reverse_right]; exact e)
  apply DFunLike.ext
  intro x
  have f := P.trivial o _ z (P.word l x)
  rw [word_append,reverse_left] at f
  exact f.symm

theorem by_simple (o : P.Obtuse) (f : ∀ i, P.Pos (P.word l (simple i))) :
    ∀ x, P.Pos x → P.Pos (P.word l x) := by
  intro x e
  refine Pos.induction o (q := fun y => P.Pos (P.word l y)) f ?_ e
  intro i y t b c
  rw [map_add]
  exact ⟨P.add_root (f i).1 c.1 ((P.word_pair l _ _).trans b),add_nonneg (f i).2 c.2⟩

theorem descent (o : P.Obtuse) (n : P.word l ≠ AddMonoidHom.id _) :
    ∃ i, P.Pos (-(P.word l (simple i))) := by
  by_contra! h
  apply n
  apply DFunLike.ext
  intro x
  exact P.trivial o l (P.by_simple o fun i =>
    ((P.word_root l (P.root i)).signs o).resolve_right (h i)) x

end Form

end QIso.Supplement.SimplyLaced
