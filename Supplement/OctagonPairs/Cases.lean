import Supplement.OctagonPairs.Reflect
import Supplement.OctagonPairs.Weights
import Supplement.OctagonPairs.Spread

/-!
# The choice of two rows

If the two outer centers commute, take those centers as rows.
Otherwise both intervening linear groups commute and supply
the rows instead. The choice uses no constants from a table
of structure coefficients.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Suzuki Multiplicative
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F} {P : Link S G}

namespace Link.Intervals
variable (D : P.Intervals)
include D
variable [Finite F] [Finite G]

omit D [Finite G] in
theorem make_rows {X : F → G} {Y U : Line F G} (R : Rows P X Y U)
    (E : P.Arc) (z : X 0 = 1) (s : Homogeneous X Y P.B3.C)
    {p q : F} (n : ¬ Commute (X p) (Y.X q)) (k : ⁅X p,Y.X q⁆ ∈ P.B3.C.pos) :
    Nonempty (IndependentShears.Family Bool F G) := by
  obtain ⟨w,e⟩ := P.B3.C.member k
  apply R.double E (w := w) _ (normalize z s e.symm)
  rintro rfl
  rw [Line.zero] at e
  exact n (commutatorElement_eq_one_iff_commute.mp e.symm)

theorem quiet_rows (c : P.Quiet) : Nonempty (IndependentShears.Family Bool F G) := by
  obtain ⟨t,n⟩ := D.detects
  refine make_rows (U := P.B1.C) ?_ D.toArc P.A0.zero P.long_weights n
    (D.long_pair (P.A0.mem t) (P.B5.C.mem 1))
  refine ⟨fun _ => rfl,fun _ _ => c _ (P.B1.C.mem _) _ (P.B5.C.mem _),
    fun _ _ => (D.last_center (P.B5.C.mem _) (P.B3.contained (P.B3.C.mem _))).symm,
    fun _ _ => D.far_comm (P.A0.mem _) (P.B3.C.mem _),?_,?_⟩
  · intro u v
    exact D.adjacent (by decide : 0+1 < 8) (P.pos0.le (P.A0.mem u))
      (P.pos1.le (P.B1.contained (P.B1.C.mem v)))
  intro a g h t
  rw [h.c5,h.c1,map_one,map_one,mul_one,mul_one]
  exact ⟨rfl,rfl⟩

theorem active_rows (c : ¬ P.Quiet) : Nonempty (IndependentShears.Family Bool F G) := by
  obtain ⟨⟨p,u,n⟩,k⟩ := D.alternate c
  have h : ¬ Commute (P.ray p 1) (P.A4.X u) := by rwa [P.ray_one]
  refine make_rows (U := P.A2) ?_ D.toArc (P.ray_zero p) (P.short_weights p) h
    (D.first_pair (P.B1.mem _) (P.A4.mem _))
  refine ⟨fun _ => rfl,k,fun _ _ => D.neighbors34 (P.B3.contained (P.B3.C.mem _))
    (P.A4.mem _),fun _ _ => D.first_middle (P.B1.mem _) (P.B3.C.mem _),
    fun _ _ => D.neighbors12 (P.B1.mem _) (P.A2.mem _),?_⟩
  intro a g s t
  rw [s.middle_line,s.left_line,map_one,map_one,one_pow,mul_one]
  exact ⟨rfl,rfl⟩

theorem two_rows : Nonempty (IndependentShears.Family Bool F G) :=
  if h : P.Quiet then D.quiet_rows h else D.active_rows h

end Link.Intervals

end QIso.Supplement.Octagon
