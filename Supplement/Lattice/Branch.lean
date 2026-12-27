import Supplement.Lattice.Steps
import Supplement.Lattice.Tall

/-!
# Detecting the leaves and the branch vertex from a path

No uniqueness of paths or classification of diagrams is used.
The input edges already force both far ends to be leaves.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SimplyLaced
open Finset
universe u v
variable {I : Type u}

namespace Shape
variable {P : Form I} (F : Shape P)

open Diagram

private theorem only_next {i j : I} {l : List I} (o : P.Obtuse)
    (n : (i::j::l).Nodup) (c : (i::j::l).IsChain P.Edge)
    (k : I) (m : k ∈ i::j::l) (h : P.Edge i k) : k = j := by
  rcases List.mem_cons.mp m with rfl|m
  · exact (P.edge_ne h rfl).elim
  rcases List.mem_cons.mp m with e|b
  · exact e
  have t := P.head_tail o n c _ b
  have a := P.edge_symm h
  rw [Form.Edge,t] at a
  omega

theorem start_leaf (o : P.Obtuse) : Leaf P.Edge F.i := by
  have g : ∀ k, P.Edge F.i k → k = F.j := by
    intro k h
    have l := only_next (i := F.i) (j := F.j) (l := (F.rest++[F.a])++[F.b])
      o F.left.1 F.left.2 k
    have r := only_next (i := F.i) (j := F.j) (l := (F.rest++[F.a])++[F.c,F.d])
      o F.right.1 F.right.2 k
    rcases List.mem_append.mp (F.every k) with b|b
    · exact l (List.mem_append.mpr (.inl b) : k ∈ F.stem ++ [F.b]) h
    rcases List.mem_cons.mp b with e|e
    · exact l (List.mem_append.mpr (.inr (List.mem_singleton.mpr e)) : k ∈ F.stem ++ [F.b]) h
    exact r (List.mem_append.mpr (.inr e) : k ∈ F.stem ++ [F.c,F.d]) h
  exact fun _ _ h t => (g _ h).trans (g _ t).symm

theorem last_leaf (o : P.Obtuse) : Leaf P.Edge F.d := by
  have n : (F.stem++[F.c,F.d]).reverse.Nodup := List.nodup_reverse.mpr F.right.1
  have c : (F.stem++[F.c,F.d]).reverse.IsChain P.Edge :=
    List.isChain_reverse.mpr (F.right.2.imp fun _ _ h => P.edge_symm h)
  rw [show (F.stem++[F.c,F.d]).reverse = F.d::F.c::F.stem.reverse by simp] at n c
  have g : ∀ k, P.Edge F.d k → k = F.c := by
    intro k h
    apply only_next o n c k _ h
    rcases List.mem_append.mp (F.every k) with b|b
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_reverse.mpr b))
    rcases List.mem_cons.mp b with rfl|p
    · have t := P.head_tail o F.short.1 F.short.2 F.d (by simp)
      rw [Form.Edge,t] at h
      omega
    simp at p
    rcases p with rfl|rfl <;> simp
  exact fun _ _ h t => (g _ h).trans (g _ t).symm

theorem before : ∃ k ∈ F.arm, P.Edge F.a k := by
  have h : F.stem.reverse.IsChain P.Edge :=
    List.isChain_reverse.mpr (F.stem_path.imp fun _ _ g => P.edge_symm g)
  rw [stem,List.reverse_append,List.reverse_singleton,List.singleton_append] at h
  cases e : F.arm.reverse with
  | nil => simp [arm] at e
  | cons k l =>
    rw [e] at h
    exact ⟨k,List.mem_reverse.mp (by rw [e]; exact List.mem_cons_self),h.rel_head⟩

variable [Fintype I]

theorem connected : P.Joined univ F.a := by
  refine ⟨mem_univ _,?_⟩
  intro S _ a t
  have along : ∀ k, Relation.ReflTransGen P.Edge F.a k → k ∈ S := by
    intro k p
    induction p with
    | refl => exact a
    | tail _ h m => exact t _ m _ (mem_univ _) h
  have h : F.stem.reverse.IsChain P.Edge :=
    List.isChain_reverse.mpr (F.stem_path.imp fun _ _ g => P.edge_symm g)
  rw [stem,List.reverse_append,List.reverse_singleton,List.singleton_append] at h
  apply eq_univ_of_forall
  intro k
  rcases List.mem_append.mp (F.every k) with e|e
  · have m := List.mem_reverse.mpr e
    rw [stem,List.reverse_append,List.reverse_singleton,List.singleton_append] at m
    exact along _ (follow h _ m)
  have b := t _ a _ (mem_univ _) F.ab
  have c := t _ a _ (mem_univ _) F.ac
  have d := t _ c _ (mem_univ _) F.cd
  simp at e
  rcases e with rfl|rfl|rfl <;> assumption

theorem branching : 3 ≤ (P.neighbors univ F.a).card := by
  obtain ⟨k,m,h⟩ := F.before
  have t := List.nodup_append.mp F.nodup
  have g := t.2.2 k (List.mem_append.mpr (.inl m))
  have u : k ≠ F.b := g _ List.mem_cons_self
  have v : k ≠ F.c := g _ (by simp)
  have w : F.b ≠ F.c := fun e => (List.nodup_cons.mp t.2.1).1 (by rw [e]; simp)
  have p : ({k,F.b,F.c} : Finset I) ⊆ P.neighbors univ F.a := by
    intro z hz
    apply P.mem_neighbors.mpr
    refine ⟨mem_univ _,?_⟩
    simp at hz
    rcases hz with rfl|rfl|rfl
    · exact h
    · exact F.ab
    · exact F.ac
  have f := card_le_card p
  simpa [u,v,w] using f

theorem branch (o : P.Obtuse) : P.Branch F.a F.i F.d := by
  have a : F.i ≠ F.d := fun t => (List.nodup_cons.mp F.distinct).1 (by rw [t]; simp)
  exact ⟨F.connected,F.branching,F.start_leaf o,F.last_leaf o,a,
    P.head_tail o F.nodup.of_append_left F.chain F.a (by simp),
    (P.symm _ _).trans (F.da o)⟩

theorem rank : Nat.card I = F.rest.length + 6 := by
  have e : (F.i::F.j::(F.rest++[F.a,F.b,F.c,F.d])).toFinset = univ :=
    eq_univ_of_forall fun k => List.mem_toFinset.mpr (F.all k)
  have z := congrArg Finset.card e
  rw [List.toFinset_card_of_nodup F.distinct,card_univ,←Nat.card_eq_fintype_card] at z
  simp at z
  rw [Nat.card_eq_fintype_card]
  omega

end Shape

end QIso.Supplement.SimplyLaced
