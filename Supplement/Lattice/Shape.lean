import Supplement.Lattice.Path
import Supplement.Lattice.Fork

/-!
# A fork specified just by edges

The stem starts with two vertices before the branch. The two
remaining arms have lengths one and two. There is no input table
of nonedges or reflection products.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SimplyLaced
open Finset
universe u v
variable {I : Type u}

structure Shape (P : Form I) where
  i : I
  j : I
  rest : List I
  a : I
  b : I
  c : I
  d : I
  distinct : (i::j::(rest++[a,b,c,d])).Nodup
  all : ∀ k, k ∈ i::j::(rest++[a,b,c,d])
  chain : (i::j::(rest++[a])).IsChain P.Edge
  ab : P.Edge a b
  ac : P.Edge a c
  cd : P.Edge c d

namespace Shape
variable {P : Form I} (F : Shape P)

abbrev arm := F.i::F.j::F.rest
abbrev stem := F.arm ++ [F.a]
abbrev seq := F.stem ++ [F.b,F.c,F.d]

theorem nodup : F.seq.Nodup := by simpa [seq,stem,arm] using F.distinct

theorem every (k : I) : k ∈ F.seq := by simpa [seq,stem,arm] using F.all k

theorem stem_path : F.stem.IsChain P.Edge := F.chain

theorem left : (F.stem ++ [F.b]).Nodup ∧ (F.stem ++ [F.b]).IsChain P.Edge := by
  have m : ((F.stem ++ [F.b]) ++ [F.c,F.d]).Nodup := by
    rw [List.append_assoc]; exact F.nodup
  refine ⟨m.of_append_left,?_⟩
  rw [stem,List.append_assoc]
  exact List.isChain_append_cons_cons.mpr ⟨F.stem_path,F.ab,.singleton _⟩

theorem right : (F.stem ++ [F.c,F.d]).Nodup ∧ (F.stem ++ [F.c,F.d]).IsChain P.Edge := by
  have t := List.nodup_append.mp F.nodup
  have m := List.nodup_cons.mp t.2.1
  refine ⟨List.nodup_append.mpr ⟨t.1,m.2,fun _ h _ g =>
    t.2.2 _ h _ (List.mem_cons_of_mem _ g)⟩,?_⟩
  rw [stem,List.append_assoc]
  exact List.isChain_append_cons_cons.mpr ⟨F.stem_path,F.ac,List.isChain_pair.mpr F.cd⟩

theorem short : [F.b,F.a,F.c,F.d].Nodup ∧ [F.b,F.a,F.c,F.d].IsChain P.Edge := by
  have e : [F.a,F.b,F.c,F.d].Nodup := ((List.nodup_cons.mp
    (List.nodup_cons.mp F.distinct).2).2).of_append_right
  refine ⟨?_,List.isChain_cons_cons.mpr
    ⟨P.edge_symm F.ab,List.isChain_cons_cons.mpr ⟨F.ac,List.isChain_pair.mpr F.cd⟩⟩⟩
  have t := List.nodup_cons.mp e
  have u := List.nodup_cons.mp t.2
  have h : F.a ≠ F.b := P.edge_ne F.ab
  exact List.nodup_cons.mpr ⟨fun p => (List.mem_cons.mp p).elim (Ne.symm h) u.1,
    List.nodup_cons.mpr ⟨fun p => t.1 (List.mem_cons_of_mem _ p),u.2⟩⟩
end Shape

end QIso.Supplement.SimplyLaced
