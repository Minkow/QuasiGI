import Supplement.MixedPair.Path

/-!
# Two generators for paths with two consecutive pairs

The split binary case uses no diagonal data. In the other
cases the two products of edge reflections act on the
diagonals by the specified weights.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.MixedPair
open Hexagon Subgroup SimplyLaced
universe v
variable {F K G : Type v} [Field F] [Field K] [Group G]

def Pinned (G : Type v) [Group G] : Prop :=
  (∃ (F : Type v) (_ : Field F) (_ : Finite F) (S : Axes F F G),
    S.Path ∧ (Nontrivial Fˣ → S.Split)) ∨
  (∃ (F K : Type v) (_ : Field F) (_ : Field K) (_ : Algebra F K) (_ : Finite K)
    (_ : Nontrivial Kˣ) (S : Axes F K G), S.Path ∧ S.Twisted)

theorem Pinned.pair (h : Pinned G) : ∃ x y : G, closure {x,y} = ⊤ := by
  rcases h with ⟨F,_,_,S,p,c⟩ | ⟨F,K,_,_,_,_,_,S,p,c⟩
  · cases subsingleton_or_nontrivial Fˣ
    · exact p.pair_binary
    exact (c inferInstance).pair p.rotation
  exact c.pair p.rotation

end QIso.Supplement.MixedPair
