import Supplement.Amalgam.Dominant

/-!
# A shortest positive pair has at least one simple member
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

def Shortest (x y : Vector I) : Prop :=
  ∀ w, P.Pos (P.word w x) → P.Pos (P.word w y) →
    ht x + ht y ≤ ht (P.word w x) + ht (P.word w y)

theorem minimum_pair (o : P.Obtuse) (r : P.Root x) (t : P.Root y) (k : -1 ≤ P.B x y) :
    ∃ w, P.Pos (P.word w x) ∧ P.Pos (P.word w y) ∧
      P.Shortest (P.word w x) (P.word w y) := by
  obtain ⟨a,m,n⟩ := P.joint_positive o r t k
  let R := {z // P.Root z}
  let f (w : List I) : R × R := (⟨_,P.word_root w r⟩,⟨_,P.word_root w t⟩)
  let h (p : R × R) := ht p.1.val + ht p.2.val
  let S : Set (R × R) := {p | p ∈ Set.range f ∧ P.Pos p.1.val ∧ P.Pos p.2.val}
  have q : S.Nonempty := ⟨f a,⟨a,rfl⟩,m,n⟩
  obtain ⟨_,⟨⟨l,rfl⟩,u,v⟩,b⟩ := Set.exists_min_image S h (Set.toFinite _) q
  refine ⟨l,u,v,?_⟩
  intro w p q
  rw [←word_append] at p q
  rw [←word_append,←word_append]
  exact b (f (w++l)) ⟨⟨_,rfl⟩,p,q⟩

variable {P}

theorem Shortest.symm (s : P.Shortest x y) : P.Shortest y x := by
  intro w a b
  rw [add_comm,add_comm (ht (P.word w y))]
  exact s w b a

theorem Shortest.one_side (s : P.Shortest x y) (o : P.Obtuse)
    (r : P.Pos x) (t : P.Pos y) (k : -1 ≤ P.B x y) :
    (∃ i, x = simple i) ∨ ∃ j, y = simple j := by
  by_contra! h
  have f (i : I) : P.B (simple i) (x+y) ≤ 0 := by
    have b := s [i] (r.reflected o (h.1 i)) (t.reflected o (h.2 i))
    rw [word_cons,word_cons,word_nil,word_nil,ht_reflect,ht_reflect] at b
    rw [map_add]
    omega
  have g : 0 < P.B x (x+y) := by rw [map_add,show P.B x x = 2 from r.1]; omega
  rw [P.left_expand] at g
  exact g.not_ge (sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (r.2 i) (f i))

end Form

end QIso.Supplement.SimplyLaced
