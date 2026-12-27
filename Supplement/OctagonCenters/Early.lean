import Supplement.RootProjection.Remove
import Supplement.RootProjection.Neighbors

/-!
# Removing the first two coordinates for the long commutator

Squaring the last-wing argument leaves only a square in the
first wing modulo the later terms. Two different target
characters now exclude that square and the next linear term.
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

theorem first_square {x : G} (m : x ∈ P.A0.pos) (t : F) :
    ∃ u, Leading (P.band true 2 5) (P.B1.C.X u) ⁅x,P.B5.C.X t⁆ := by
  obtain ⟨y,s,e⟩ := P.B5.is_square (P.B5.C.mem t)
  have k := commutator_le.mp (D.inside true (by decide : 0 < 5) (by decide)) _
    (P.pos0.le m) _ (D.pos5.le s)
  obtain ⟨v,n,h⟩ := D.doubled (by decide : 1 < 5) (by decide) (D.pos5.le s) k
  obtain ⟨u,q⟩ := P.B1.C.member (P.B1.squares (P.pos1.ge n))
  exact ⟨u,by rw [q,←e]; exact h⟩

theorem remove_first {x : G} (m : x ∈ P.A0.pos) (t : F) :
    ⁅x,P.B5.C.X t⁆ ∈ P.band true 2 5 := by
  apply D.discard (by decide : 1 < 5) (by decide) (P.B1.contained.trans P.pos1.le)
    (P.B5.contained.trans D.pos5.le) (σ := RingEquiv.refl F) _ (D.first_square m) t
  intro b
  obtain ⟨w,rfl⟩ := rho_onto S b
  obtain ⟨g,h⟩ := P.characters 1 w
  refine ⟨g,?_,?_,?_,h.on_band D.toArc (by decide) (by decide)⟩
  · obtain ⟨v,rfl⟩ := P.A0.member m
    rw [h.linear,Units.val_one,one_mul]
  · intro v
    rw [h.c5,map_one,one_mul]
  intro v
  rw [h.c1,one_mul]
  rfl

theorem remove_second {x : G} (m : x ∈ P.A0.pos) (t : F) :
    ⁅x,P.B5.C.X t⁆ ∈ P.band true 3 5 := by
  apply D.discard_full (by decide : 2 < 5) (by decide) P.pos2
    (P.B5.contained.trans D.pos5.le) (σ := S.σ) _ (D.remove_first m) t
  intro b
  obtain ⟨w,rfl⟩ := rho_onto S b
  obtain ⟨g,h⟩ := P.characters 1 w
  refine ⟨g,?_,?_,?_,h.on_band D.toArc (by decide) (by decide)⟩
  · obtain ⟨v,rfl⟩ := P.A0.member m
    rw [h.linear,Units.val_one,one_mul]
  · intro v
    rw [h.c5,map_one,one_mul]
  intro v
  rw [h.left_line,map_one,one_mul,←tau_rho,tau_val]

end Link.Intervals

end QIso.Supplement.Octagon
