import Supplement.Lattice.Positive

/-!
# Descent to a simple root

Height induction gives a useful local criterion for all positive
roots. In particular every root is the image of a simple one under
a word in the simple reflections.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SimplyLaced
open Finset
universe u v
variable {I : Type u}

variable [Fintype I] {P : Form I} {x : Vector I}

def ht (v : Vector I) := ∑ i, v i

@[simp] theorem ht_simple (i : I) : ht (simple i) = 1 := by simp [ht,simple]

theorem ht_add (v w : Vector I) : ht (v+w) = ht v + ht w := by
  simp [ht,sum_add_distrib]

theorem ht_sub (v w : Vector I) : ht (v-w) = ht v - ht w := by
  simp [ht,sum_sub_distrib]

@[simp] theorem ht_neg (v : Vector I) : ht (-v) = -ht v := by simp [ht,sum_neg_distrib]

namespace Form

theorem Pos.height (e : P.Pos x) : 0 < ht x := by
  obtain ⟨i,h⟩ := e.support
  exact sum_pos' (fun j _ => e.2 j) ⟨i,mem_univ i,h⟩

theorem Pos.induction (o : P.Obtuse) {q : Vector I → Prop}
    (base : ∀ i, q (simple i))
    (step : ∀ i y, P.Pos y → P.B (simple i) y = -1 → q y → q (simple i+y))
    {x : Vector I} (e : P.Pos x) : q x := by
  by_cases n : ∃ i, x = simple i
  · obtain ⟨i,rfl⟩ := n
    exact base i
  push Not at n
  obtain ⟨i,h,f⟩ := e.descend o n
  have b : P.B (simple i) (x-simple i) = -1 := by rw [map_sub,h,P.base]; decide
  have r := Pos.induction o base step f
  simpa only [add_sub_cancel] using step i _ f b r
termination_by (ht x).toNat
decreasing_by
  have z := e.height
  rw [ht_sub,ht_simple]
  omega

theorem Pos.orbit (e : P.Pos x) (o : P.Obtuse) :
    ∃ (l : List I) (i : I), P.word l (simple i) = x := by
  refine Pos.induction o (q := fun y => ∃ l i, P.word l (simple i) = y) (fun i => ⟨[],i,rfl⟩) ?_ e
  rintro i y _ h ⟨l,j,rfl⟩
  refine ⟨i::l,j,?_⟩
  rw [word_cons,reflect_def,h,neg_one_smul,sub_neg_eq_add,add_comm]

theorem Root.orbit (e : P.Root x) (o : P.Obtuse) :
    ∃ (l : List I) (i : I), P.word l (simple i) = x := by
  rcases e.signs o with h|h
  · exact h.orbit o
  obtain ⟨l,i,t⟩ := h.orbit o
  exact ⟨l++[i],i,by rw [word_append,word_cons,word_nil,reflect_self,map_neg,t,neg_neg]⟩

theorem Pos.indecomposable {y : Vector I} (e : P.Pos x) (f : P.Pos y) (i : I) :
    x + y ≠ simple i := by
  intro b
  have g := congrArg ht b
  rw [ht_add,ht_simple] at g
  have := e.height
  have := f.height
  omega
end Form

end QIso.Supplement.SimplyLaced
