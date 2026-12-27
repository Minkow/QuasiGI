import Supplement.OvoidPanel.Action
import Supplement.OvoidPanel.Weights
import Mathlib.GroupTheory.NoncommCoprod

/-!
# An edge between a linear group and a Suzuki group

The only compatibility needed here is the action of each
diagonal subgroup on the two signs of the other root group.
Commutation of the two diagonal subgroups is a consequence.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Ovoid Suzuki
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Twist F}

structure Link {F : Type v} [Field F] [CharP F 2] (S : Twist F)
    (G : Type v) [Group G] where
  A : Axis F G
  B : Wing S G
  onA : ∀ b, SimplyLaced.Weight A (B.scale b) (crossChar S b)⁻¹
  onB : ∀ a, B.Weight (A.scale a) a⁻¹

namespace Link
variable (P : Link S G)

def firstScale : Fˣ →* G where
  toFun := P.A.scale
  map_one' := SimplyLaced.Weight.scale_one P.A
  map_mul' := SimplyLaced.Weight.scale_mul P.A

theorem commute (a b : Fˣ) : Commute (P.firstScale a) (P.B.scale b) :=
  (show Commute (P.B.scale b) (P.A.scale a) from
    mul_inv_eq_iff_eq_mul.mp ((P.onA b).central a)).symm

def t := P.firstScale.noncommCoprod P.B.scale P.commute

theorem scales (a b : Fˣ) : P.t (a,b) = P.A.scale a * P.B.scale b := rfl

theorem first_mem (a : Fˣ) : P.A.scale a ∈ P.t.range :=
  ⟨(a,1),by rw [P.scales,map_one,mul_one]⟩

theorem second_mem (a : Fˣ) : P.B.scale a ∈ P.t.range :=
  ⟨(1,a),by rw [P.scales,SimplyLaced.Weight.scale_one,one_mul]⟩

theorem wtA (a b : Fˣ) : SimplyLaced.Weight P.A (P.t (a,b)) (a^2 * (crossChar S b)⁻¹) := by
  constructor
  · intro x
    rw [P.scales,map_mul,MulAut.mul_apply,(P.onA b).pos,
      (SimplyLaced.Weight.diagonal P.A a).pos,Units.val_mul,mul_assoc]
  intro x
  rw [P.scales,map_mul,MulAut.mul_apply,(P.onA b).neg,
    (SimplyLaced.Weight.diagonal P.A a).neg,mul_comm (a^2),mul_inv_rev,
    Units.val_mul,mul_assoc]

theorem wtB (a b : Fˣ) : P.B.Weight (P.t (a,b)) (a⁻¹ * b) := by
  constructor
  · intro p
    rw [P.scales,map_mul,MulAut.mul_apply,P.B.diagonal,(P.onB a).pos,stretch_units]
  intro p
  rw [P.scales,map_mul,MulAut.mul_apply,(P.B.weights b).neg,(P.onB a).neg,stretch_units,
    mul_comm (a⁻¹),mul_inv_rev]

end Link

end QIso.Supplement.Octagon
