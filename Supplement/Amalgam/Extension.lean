import Supplement.Amalgam.Rotate
import Supplement.Split.Data

/-!
# Extending rank-two data to a full root labelling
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

theorem single (r : P.Root x) : ⁅D.A x,D.A x⁆ = ⊥ := by
  obtain ⟨l,i,u⟩ := r.orbit D.obtuse
  apply D.idle l.reverse r r
  rw [←u,P.reverse_left,D.pos,eq_bot_iff,commutator_le]
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
  rw [mem_bot,commutatorElement_eq_one_iff_mul_comm,←Axis.plus,←Axis.plus,add_comm]

theorem still (r : P.Root x) (t : P.Root y) (h : 0 ≤ P.B x y) : ⁅D.A x,D.A y⁆ = ⊥ := by
  by_cases e : x = y
  · subst y; exact D.single r
  have m := P.strict r t e
  by_cases a : P.B x y = 0
  · exact D.perpendicular r t a
  exact D.acute r t (by omega)

def toLocal : LocalData P K G where
  obtuse := D.obtuse
  frame := D.F
  A := D.A
  pos := D.pos
  neg := D.neg
  motion := D.motion
  upper := fun _ _ r t k => (D.edge r t k).le
  commute := fun _ _ r t k _ a _ b => StringLaw.quiet (D.still r t k) a b

end RankTwo

end QIso.Supplement.SimplyLaced
