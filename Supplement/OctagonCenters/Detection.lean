import Supplement.OctagonCenters.Far

/-!
# A reflection detects the long commutator

If the entire first linear group fixed the chosen nonidentity
element of the last center, then the opposite linear group
would fix it too. Their reflection takes it to a disjoint
group, a contradiction.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Suzuki
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F} {P : Link S G}

namespace Link.Intervals
variable (D : P.Intervals)
include D
variable [Finite F] [Finite G]

theorem detects : ∃ t, ¬ Commute (P.A0.X t) (P.B5.C.X 1) := by
  by_contra! h
  have o : Commute (P.A.Y (-1)) (P.B5.C.X 1) := by
    have k := (D.far_comm (P.A0.mem 1) (P.B3.C.mem 1)).map (MulAut.conj P.A.s)
    change Commute (MulAut.conj P.A.s (P.A.X 1))
      (MulAut.conj P.A.s (MulAut.conj P.A.s (P.B5.C.X 1))) at k
    rw [←MulAut.mul_apply,←map_mul,show P.A.s * P.A.s = 1 from P.square true,
      map_one,MulAut.one_apply,MulAut.conj_apply,Axis.s,P.A.reflect,
      mul_inv_cancel_right] at k
    exact k
  have c : Commute P.A.s (P.B5.C.X 1) :=
    ((h 1).mul_left o).mul_left (h 1)
  have e : P.B3.C.X 1 = P.B5.C.X 1 := c.mul_inv_cancel
  have v : P.B5.C.X 1 ∈ P.root true 3 ⊓ P.band true 4 6 := by
    refine ⟨?_,P.in_band (by decide : 4 ≤ 5) (by decide) (D.pos5.le
      (P.B5.contained (P.B5.C.mem 1)))⟩
    rw [←e]
    exact P.pos3.le (P.B3.contained (P.B3.C.mem 1))
  rw [D.apart true (by decide : 3 < 6) (by decide),mem_bot] at v
  exact one_ne_zero (P.B5.C.faithful (v.trans P.B5.C.zero.symm))

end Link.Intervals

end QIso.Supplement.Octagon
