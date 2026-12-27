import Supplement.Lattice.Shape

/-!
# Deriving the path conditions and the two initial steps

The two paths through the branch vertex give all orthogonalities
needed for a step in the stem.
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

private theorem after {r s t l : List I} {i j : I} (o : P.Obtuse)
    (d : (l++r).Nodup) (h : (l++r).IsChain P.Edge) (e : l = s++i::j::t) :
    ∀ k ∈ t++r, P.B (simple k) (simple i) = 0 := by
  rw [e,List.append_assoc] at d h
  exact P.head_tail o d.of_append_right (List.isChain_split.mp h).2

theorem steps (o : P.Obtuse) : F.stem.IsChain (P.Step F.seq) := by
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro i j s t e
  have n := F.nodup.of_append_left
  have h := F.stem_path
  rw [e] at n h
  refine ⟨s,t++[F.b,F.c,F.d],?_,(List.isChain_append_cons_cons.mp h).2.1,?_,
    P.past o n h⟩
  · rw [seq,e,List.append_assoc]; rfl
  have l := after o F.left.1 F.left.2 e
  have r := after o F.right.1 F.right.2 e
  intro k m
  rcases List.mem_append.mp m with v|v
  · exact l _ (List.mem_append.mpr (.inl v))
  rcases List.mem_cons.mp v with p|p
  · exact l _ (List.mem_append.mpr (.inr (List.mem_singleton.mpr p)))
  exact r _ (List.mem_append.mpr (.inr p))

theorem entry (o : P.Obtuse) : ∃ k, P.Step F.seq F.i F.j ∧ P.Step F.seq F.j k := by
  have t : (F.i::F.j::(F.rest++[F.a])).IsChain (P.Step F.seq) := F.steps o
  obtain ⟨k,l,e⟩ : ∃ k l, F.rest++[F.a] = k::l := by
    cases d : F.rest++[F.a] with
    | nil => simp at d
    | cons k l => exact ⟨k,l,rfl⟩
  rw [e] at t
  exact ⟨k,t.rel_head,(List.isChain_cons_cons.mp t).2.rel_head⟩

theorem da (o : P.Obtuse) : P.B (simple F.d) (simple F.a) = 0 :=
  P.head_tail o (List.nodup_cons.mp F.short.1).2
    (List.isChain_cons_cons.mp F.short.2).2 _ List.mem_cons_self

def fork (o : P.Obtuse) : Fork P where
  stem := F.stem
  start := F.i
  hub := F.a
  b := F.b
  c := F.c
  d := F.d
  distinct := F.nodup
  all := F.every
  branch := List.mem_append.mpr (.inr List.mem_cons_self)
  path := follow (i := F.i) (l := F.j::(F.rest++[F.a])) (F.steps o)
  ba := P.edge_symm F.ab
  ca := P.edge_symm F.ac
  da := F.da o
  bc := (P.symm _ _).trans (P.head_tail o F.short.1 F.short.2 F.c List.mem_cons_self)
  bd := (P.symm _ _).trans (P.head_tail o F.short.1 F.short.2 F.d (by simp))
  cd := F.cd

end Shape

end QIso.Supplement.SimplyLaced
