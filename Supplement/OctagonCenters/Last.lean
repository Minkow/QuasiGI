import Supplement.OctagonCenters.Early
import Supplement.OctagonCenters.Shape

/-!
# The long commutator lies on the middle central line

The final projection is taken in the reverse order. Its
putative linear character is the square of the parameter,
again incompatible with the source character.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Suzuki
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F} {P : Link S G}

theorem normalizes_of_commute {H N : Subgroup G}
    (h : ∀ x ∈ H, ∀ y ∈ N, Commute x y) : H ≤ N.normalizer := by
  intro x m
  apply mem_normalizer_iff.mpr
  intro y
  constructor
  · intro n
    rwa [(h x m y n).mul_inv_cancel]
  intro n
  have k := (h x m _ n).inv_left.mul_inv_cancel
  rw [inv_inv,←mul_assoc x⁻¹,inv_mul_cancel_left,inv_mul_cancel_right] at k
  rwa [k]

namespace Link.Intervals
variable (D : P.Intervals) [Finite F] [Finite G]
include D

omit D [Finite G] in
theorem last_projection {x : G} (m : x ∈ P.A0.pos) :
    Mismatch S (S.σ.trans S.σ) x P.B5.C P.A4 P.B3.C.pos := by
  intro b
  obtain ⟨w,rfl⟩ := rho_onto S b
  obtain ⟨g,h⟩ := P.characters 1 w
  refine ⟨g,?_,?_,?_,?_⟩
  · obtain ⟨v,rfl⟩ := P.A0.member m
    rw [h.linear,Units.val_one,one_mul]
  · intro v
    rw [h.c5,map_one,one_mul]
  · intro v
    rw [h.middle_line,map_one,one_mul,Units.val_pow_eq_pow_val,
      RingEquiv.trans_apply,S.twice]
  intro n r
  obtain ⟨v,rfl⟩ := P.B3.C.member r
  rw [h.c3]
  exact P.B3.C.mem _

theorem long_pair {x y : G} (m : x ∈ P.A0.pos) (n : y ∈ P.B5.C.pos) :
    ⁅x,y⁆ ∈ P.B3.C.pos := by
  obtain ⟨t,rfl⟩ := P.B5.C.member n
  refine eliminate (last_projection m) ?_ ?_ ?_ ?_ ?_ t
  · have d := D.apart true (by decide : 3 < 5) (by decide)
    rw [P.singleton] at d
    rw [inf_comm]
    exact eq_bot_iff.mpr ((inf_le_inf (P.B3.contained.trans P.pos3.le) D.pos4.le).trans_eq d)
  · exact normalizes_of_commute fun _ p _ q => (D.neighbors34 (P.B3.contained q) p).symm
  · exact normalizes_of_commute fun _ p _ q => D.last_center p (P.B3.contained q)
  · apply commutator_le.mpr
    intro y a v b
    rw [(D.neighbors45 b (P.B5.contained a)).symm.commutator_eq]
    exact one_mem _
  intro s
  obtain ⟨v,p,w,q,k⟩ := D.final_two (P.B5.C.mem s) (D.remove_second m s)
  obtain ⟨u,rfl⟩ := P.A4.member q
  exact ⟨u,v,p,(D.neighbors34 (P.B3.contained p) q).symm.eq.trans k⟩

end Link.Intervals

end QIso.Supplement.Octagon
