import Supplement.Lattice.Uniqueness

/-!
# A word interchanging the positive and negative systems

Maximality forces every simple root to change sign. The resulting
map on positive roots, after negation, preserves indecomposability.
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

def Opposes (l : List I) := ∀ x, P.Pos x → P.Pos (-(P.word l x))

variable [Fintype I]

theorem longest (o : P.Obtuse) : ∃ l, P.Opposes l := by
  obtain ⟨l,m⟩ := P.maximum
  have h : ∀ i, P.Pos (-(P.word l (simple i))) := fun i =>
    ((P.word_root l (P.root i)).signs o).resolve_left fun p =>
      (m _).not_gt (P.increase o p)
  refine ⟨l,fun x hx => ?_⟩
  refine Pos.induction o (q := fun y => P.Pos (-(P.word l y))) h ?_ hx
  intro i y k e t
  have r := P.neg (P.word_root l (P.add_root (P.root i) k.1 e))
  exact ⟨r,by rw [map_add,neg_add]; exact add_nonneg (h i).2 t.2⟩

namespace Opposes
variable {P} {l : List I} (h : P.Opposes l)

include h

theorem reverse (o : P.Obtuse) : P.Opposes l.reverse := by
  intro x e
  refine ((P.word_root _ e.1).signs o).resolve_left ?_
  intro a
  have f := h _ a
  rw [reverse_right] at f
  exact e.exclusive f

theorem square (o : P.Obtuse) (x : Vector I) : P.word l (P.word l x) = x := by
  have g : ∀ y, P.Pos y → P.Pos (P.word (l++l) y) := by
    intro y e
    have r := h _ (h _ e)
    rwa [map_neg,neg_neg,←word_append] at r
  exact (P.word_append _ _ _).symm.trans (P.trivial o _ g x)

theorem simple_image (o : P.Obtuse) (i : I) : ∃ j, P.word l (simple i) = -simple j := by
  have e := h _ (P.simple_pos i)
  by_contra! n
  obtain ⟨j,_,g⟩ := e.descend o (fun j f => n j (neg_eq_iff_eq_neg.mp f))
  have t := (h _ (P.simple_pos j)).indecomposable (h _ g) i
  rw [←neg_add,←map_add,add_sub_cancel,map_neg,neg_neg,h.square o] at t
  exact t rfl

theorem flip (o : P.Obtuse) :
    ∃ f : Equiv.Perm I, ∀ i, P.word l (simple i) = -simple (f i) := by
  choose f e using h.simple_image o
  have m : Function.Injective f := by
    intro i j k
    have t := P.word_injective l ((e i).trans (by rw [k,e j]))
    by_contra d
    have u := congrFun t i
    rw [simple_self,simple_other d] at u
    exact one_ne_zero u
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp m),e⟩
end Opposes

end Form

end QIso.Supplement.SimplyLaced
