import Supplement.Split.Bracket
import Supplement.Lattice.Budget
import Supplement.Fork.Pair

/-!
# The simple diagram and the generating pair from local data

The prescribed edges force the rest of the diagram. Upper
commutator bounds already yield the lower bounds needed for
generation.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

namespace LocalData
variable (D : LocalData P K G)

variable [Fintype I]

theorem adjacent : D.frame.adjacent = P.Edge := by
  funext i j
  apply propext
  rw [Panels.Frame.adjacent,←D.pos,←D.pos]
  constructor
  · intro n
    have b : P.B (simple i) (simple j) < 0 :=
      lt_of_not_ge fun e => n (D.commute _ _ (P.root i) (P.root j) e)
    by_cases e : i = j
    · subst j
      rw [P.base] at b
      omega
    exact (P.entries D.obtuse e).resolve_right b.ne
  intro e h
  obtain ⟨g,a,n⟩ := D.element (P.root i)
  obtain ⟨t,b,m⟩ := D.element (P.root j)
  exact m (D.detects (P.root i) (P.root j) e a n b (h g a t b))

theorem small (S : Shape P) : Diagram.Small D.frame.adjacent := by
  rw [D.adjacent]
  exact P.small D.obtuse S.connected

variable [Finite K]

theorem entry (S : Shape P) (c : D.roots.Cartan) :
    D.roots.Entry (S.fork D.obtuse) := by
  obtain ⟨k,h,g⟩ := S.entry D.obtuse
  exact fun _ => ⟨c,S.j,k,h,g⟩

theorem pair (S : Shape P) (c : D.roots.Cartan) : ∃ x y : G, closure {x,y} = ⊤ :=
  D.roots.generators _ (D.entry S c)

end LocalData

end QIso.Supplement.SimplyLaced
