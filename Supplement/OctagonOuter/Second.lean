import Supplement.OctagonOuter.Recognize
import Supplement.OctagonOuter.Restriction

/-!
# Action of the aligned stabilizer on the Suzuki end

Fixing both signs gives an actual automorphism of the
embedded chart group. The two signs identify its ordered
pair of Sylows, so its image lies in their solvable stabilizer.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon MulAction
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F} {P : Link S G}

abbrev Stabilizer [Finite F] (T : Suzuki.Twist F) :=
  Unital.both ((Suzuki.action T).sylow Suzuki.orders) ((Suzuki.action T).other Suzuki.orders)

theorem small [Finite F] (T : Suzuki.Twist F) : IsSolvable (Stabilizer T) := by
  letI := Suzuki.simple T
  letI := (Suzuki.action T).diagonal_cyclic Suzuki.orders
  exact Unital.solvable_pair ((Suzuki.action T).abelian Suzuki.orders (Suzuki.rigid T))

namespace Link.Intervals
variable (D : P.Intervals) [Finite F] [Finite G]
include D

theorem invariant (a : P.both) : a.val • P.B.j.range = P.B.j.range := by
  rw [←P.B.span,show a.val • (P.B.pos ⊔ P.B.neg) =
    (a.val • P.B.pos) ⊔ (a.val • P.B.neg) from Subgroup.map_sup _ _ a.val.toMonoidHom]
  exact congrArg₂ (· ⊔ ·) (D.positive_end a.property false) (D.negative a.property false)

def chart (a : P.both) := restrict P.B.faithful (D.invariant a)

theorem chart_apply (a : P.both) (g : Suzuki.group S) :
    P.B.j (D.chart a g) = a.val (P.B.j g) := restrict_apply _ _ _

theorem fixes (a : P.both) : D.chart a ∈ Stabilizer S := by
  constructor
  · apply mem_stabilizer_iff.mpr
    apply Sylow.ext
    exact restrict_stable P.B.faithful (D.invariant a) (L := S.chart.roots)
      (D.positive_end a.property false)
  apply mem_stabilizer_iff.mpr
  apply Sylow.ext
  apply restrict_stable P.B.faithful (D.invariant a) (L := move S.chart.W S.chart.roots)
  rw [←P.B.image]
  exact D.negative a.property false

def action : P.both →* Stabilizer S where
  toFun a := ⟨D.chart a,D.fixes a⟩
  map_one' := by
    apply Subtype.ext
    apply MulEquiv.ext
    intro x
    apply P.B.faithful
    exact D.chart_apply 1 x
  map_mul' a b := by
    apply Subtype.ext
    apply MulEquiv.ext
    intro x
    apply P.B.faithful
    change P.B.j (D.chart (a*b) x) = P.B.j (D.chart a (D.chart b x))
    rw [D.chart_apply,D.chart_apply,D.chart_apply]
    rfl

theorem kernel (a : D.action.ker) {x : G} (h : x ∈ P.B.j.range) :
    a.val.val x = x := by
  obtain ⟨y,rfl⟩ := h
  have t : D.chart a.val = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp a.property)
  rw [←D.chart_apply,t,MulAut.one_apply]

end Link.Intervals

end QIso.Supplement.Octagon
