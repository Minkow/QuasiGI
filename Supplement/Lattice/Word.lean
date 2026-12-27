import Supplement.Lattice.Positive

/-!
# Conjugating reflections by a word

If a word carries one simple root to another, the corresponding
simple reflections can be interchanged across that word.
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

@[simp] theorem reverse_left (l : List I) (x : Vector I) :
    P.word l.reverse (P.word l x) = x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.reverse_cons,word_append,word_cons,word_cons,word_nil,reflect_twice,ih]

@[simp] theorem reverse_right (l : List I) (x : Vector I) :
    P.word l (P.word l.reverse x) = x := by
  simpa only [List.reverse_reverse] using P.reverse_left l.reverse x

theorem word_pair (l : List I) (x y : Vector I) :
    P.B (P.word l x) (P.word l y) = P.B x y := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [word_cons,word_cons,preserve,ih]

theorem switch {i j : I} {l : List I} (h : P.word l (simple i) = simple j)
    (x : Vector I) : P.word l (P.reflect i x) = P.reflect j (P.word l x) := by
  rw [reflect_def,map_sub,map_zsmul,reflect_def,←h,word_pair]

variable [Fintype I]

theorem crossing (o : P.Obtuse) {x : Vector I} {l : List I}
    (e : P.Pos x) (h : P.Pos (-(P.word l x))) :
    ∃ u v i, l = u ++ i :: v ∧ P.word v x = simple i := by
  induction l with
  | nil => exact (e.exclusive h).elim
  | cons i l ih =>
    rcases (P.word_root l e.1).signs o with t|t
    · by_cases g : P.word l x = simple i
      · exact ⟨[],l,i,rfl,g⟩
      exact ((t.reflected o g).exclusive h).elim
    obtain ⟨u,v,j,rfl,b⟩ := ih t
    exact ⟨i::u,v,j,rfl,b⟩

/-- Delete the first reflection and its matching crossing. -/
theorem shorten (o : P.Obtuse) (i : I) (l : List I)
    (f : ∀ x, P.Pos x → P.Pos (P.word (i::l) x)) :
    ∃ t : List I, t.length < (i::l).length ∧ ∀ x, P.word (i::l) x = P.word t x := by
  have k : P.Pos (-(P.word l.reverse (simple i))) := by
    refine ((P.word_root l.reverse (P.root i)).signs o).resolve_left ?_
    intro h
    have r := f _ h
    rw [word_cons,reverse_right,reflect_self] at r
    exact (P.simple_pos i).exclusive r
  obtain ⟨u,v,j,e,g⟩ := P.crossing o (P.simple_pos i) k
  have z : l = v.reverse ++ j :: u.reverse := by
    simpa using congrArg List.reverse e
  refine ⟨v.reverse ++ u.reverse,by rw [z]; simp; omega,?_⟩
  intro x
  rw [word_cons,z,word_append,word_cons,word_append]
  have a : P.word v.reverse (simple j) = simple i := by rw [←g,reverse_left]
  rw [P.switch a,reflect_twice]

theorem trivial (o : P.Obtuse) (l : List I)
    (f : ∀ x, P.Pos x → P.Pos (P.word l x)) : ∀ x, P.word l x = x := by
  cases l with
  | nil => exact fun _ => rfl
  | cons i l =>
    obtain ⟨t,h,e⟩ := P.shorten o i l f
    have g := trivial o t (fun x hx => by rw [←e]; exact f x hx)
    exact fun x => (e x).trans (g x)
termination_by l.length

end Form

end QIso.Supplement.SimplyLaced
