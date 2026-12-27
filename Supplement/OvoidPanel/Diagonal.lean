import Supplement.OvoidPanel.Link

/-!
# A torus element moving just the linear end

A full turn of the two simple reflections recovers the missing
coroot. This single orbit of commuting diagonals suffices for the
two-generator construction.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Ovoid Suzuki
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Twist F}

namespace Link
variable (P : Link S G)

def oneSide : Fˣ →* G := P.t.comp ((preimage S).prod (preimage S))
def n := P.A.s * P.B.s

theorem acts (a : Fˣ) : SimplyLaced.Weight P.A (P.oneSide a) a := by
  have h := P.wtA (preimage S a) (preimage S a)
  rw [left_val] at h
  exact h

theorem stays [Finite F] (a : Fˣ) {x : G} (h : x ∈ P.B.j.range) :
    Commute (P.oneSide a) x :=
  (P.wtB (preimage S a) (preimage S a)).identity (inv_mul_cancel _) h

theorem rotated [Finite F] (a : Fˣ) :
    MulAut.conj P.n (P.oneSide a) = P.A.scale a⁻¹ * P.oneSide a := by
  rw [n,map_mul,MulAut.mul_apply]
  have e : MulAut.conj P.B.s (P.oneSide a) = P.oneSide a :=
    (P.stays a (x := P.B.s) ⟨_,rfl⟩).symm.mul_inv_cancel
  rw [e,(P.acts a).through]

theorem second_weight (a : Fˣ) :
    P.B.Weight (P.A.scale a⁻¹) a := by
  simpa only [inv_inv] using P.onB a⁻¹

theorem reflect (a : Fˣ) :
    SimplyLaced.Weight P.A (P.A.scale a⁻¹ * P.oneSide a) a⁻¹ := by
  have e : a⁻¹ ^ 2 * a = a⁻¹ := by rw [sq,mul_assoc,inv_mul_cancel,mul_one]
  have r := SimplyLaced.Weight.diagonal P.A a⁻¹
  constructor
  · intro x
    rw [map_mul,MulAut.mul_apply,(P.acts a).pos,r.pos,←mul_assoc,
      ←Units.val_mul,e]
  intro x
  rw [map_mul,MulAut.mul_apply,(P.acts a).neg,r.neg,←mul_assoc,
    ←Units.val_mul,←mul_inv_rev,mul_comm a,e]

end Link

end QIso.Supplement.Octagon
