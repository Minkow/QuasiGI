import Supplement.Lattice.Degree

/-!
# Paths in the diagram have no chords

On a path of distinct vertices, the tail sum has squared length
two. Its inner product with the first vertex is at least minus
one, which is already accounted for by the second vertex.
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

theorem path_root (o : P.Obtuse) {i : I} {t : List I} (d : (i::t).Nodup)
    (c : (i::t).IsChain P.Edge) : P.Root (total (i::t).toFinset) := by
  induction t generalizing i with
  | nil => simpa [total] using P.root i
  | cons j l ih =>
    rw [List.nodup_cons] at d
    rw [List.isChain_cons_cons] at c
    rw [List.toFinset_cons]
    exact P.extend o (ih d.2 c.2) (List.mem_toFinset.mpr List.mem_cons_self)
      (fun h => d.1 (List.mem_toFinset.mp h)) (P.edge_symm c.1)

theorem head_tail (o : P.Obtuse) {i j : I} {t : List I} (d : (i::j::t).Nodup)
    (c : (i::j::t).IsChain P.Edge) : ∀ k ∈ t, P.B (simple k) (simple i) = 0 := by
  rw [List.nodup_cons] at d
  rw [List.isChain_cons_cons] at c
  have e := P.path_root o d.2 c.2
  have p : simple i ≠ -total (j::t).toFinset := by
    intro f
    have h := congrFun f i
    have z : i ∉ (j::t).toFinset := fun a => d.1 (List.mem_toFinset.mp a)
    rw [simple_self,Pi.neg_apply,total_coord,if_neg z,neg_zero] at h
    exact one_ne_zero h
  have u := P.strict (P.root i) (P.neg e) p
  have n := (List.nodup_cons.mp d.2).1
  rw [map_neg,P.total_pair,List.toFinset_cons,sum_insert (by simpa using n),
    show P.B (simple i) (simple j) = -1 from c.1] at u
  have k : ∀ r ∈ t.toFinset, P.B (simple i) (simple r) ≤ 0 :=
    fun r h => o _ _ (fun a => d.1 (a ▸ List.mem_cons_of_mem _ (List.mem_toFinset.mp h)))
  have z := sum_nonpos k
  intro r h
  exact (P.symm _ _).trans ((sum_eq_zero_iff_of_nonpos k).mp (by omega) _
    (List.mem_toFinset.mpr h))

theorem past (o : P.Obtuse) {s t : List I} {i j : I} (d : (s++i::j::t).Nodup)
    (c : (s++i::j::t).IsChain P.Edge) : ∀ k ∈ s, P.B (simple k) (simple j) = 0 := by
  have g : (s++i::[j]).Nodup := by
    have e : ((s++i::[j]) ++ t).Nodup := by simpa using d
    exact e.of_append_left
  have e := List.isChain_append_cons_cons.mp c
  have h : (s++i::[j]).IsChain P.Edge :=
    List.isChain_append_cons_cons.mpr ⟨e.1,e.2.1,.singleton _⟩
  have k : (s++i::[j]).reverse.IsChain P.Edge :=
    List.isChain_reverse.mpr (h.imp fun _ _ a => P.edge_symm a)
  have b : (s++i::[j]).reverse.Nodup := List.nodup_reverse.mpr g
  rw [show (s++i::[j]).reverse = j::i::s.reverse by simp] at b k
  exact fun r hr => P.head_tail o b k r (List.mem_reverse.mpr hr)

end Form

theorem follow {r : I → I → Prop} {i : I} {l : List I} (c : (i::l).IsChain r) :
    ∀ j ∈ i::l, Relation.ReflTransGen r i j := by
  induction l generalizing i with
  | nil =>
    intro j h
    obtain rfl := List.mem_singleton.mp h
    exact .refl
  | cons k l ih =>
    intro j h
    rcases List.mem_cons.mp h with rfl|h
    · exact .refl
    rw [List.isChain_cons_cons] at c
    exact .head c.1 (ih c.2 j h)

end QIso.Supplement.SimplyLaced
