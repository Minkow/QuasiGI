import Supplement.Amalgam.Uniqueness

/-!
# The two root labels above each positive vector
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

namespace RankTwo
variable (D : RankTwo P K G)

variable [Fintype I] {x y : Vector I} {i j : I}

def label (b : Bool) (x : Vector I) : Subgroup G :=
  if p : P.Pos x then Classical.choose (D.path_exists b p) else ⊥

theorem realizes (b : Bool) (p : P.Pos x) : D.Path b x (D.label b x) := by
  rw [label,dif_pos p]
  exact Classical.choose_spec (D.path_exists b p)

theorem label_simple (b : Bool) (i : I) : D.label b (simple i) = D.U i b :=
  (D.realizes b (P.simple_pos i)).simple_value rfl

theorem extend (b : Bool) (p : P.Pos x) (k : P.B (simple i) x = -1) :
    D.label b (simple i+x) = move (D.s i) (D.label b x) := by
  have r : P.Pos (simple i+x) :=
    ⟨P.add_root (P.root i) p.1 k,add_nonneg (P.simple_pos i).2 p.2⟩
  exact (D.realizes b r).unique (.step i p k (D.realizes b p))

theorem descend (b : Bool) (p : P.Pos x) (k : P.B (simple i) x = 1) :
    D.label b x = move (D.s i) (D.label b (x-simple i)) := by
  have u : P.B (simple i) (x-simple i) = -1 := by rw [map_sub,k,P.base]; decide
  simpa only [add_sub_cancel] using D.extend b (p.lower D.obtuse k) u

end RankTwo

end QIso.Supplement.SimplyLaced
