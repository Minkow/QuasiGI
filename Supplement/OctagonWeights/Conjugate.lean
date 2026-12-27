import Supplement.OctagonWeights.Units
import Supplement.OvoidPanel.Diagonal

/-!
# Transporting the two simple characters

The action of a reflection on a diagonal follows from its
rank-one relation. In the Suzuki coordinate the correction is
an inverse square.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Suzuki
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F} {P : Link S G}

structure Weights (P : Link S G) (g : G) (a b : Fˣ) : Prop where
  left : SimplyLaced.Weight P.A g a
  right : P.B.Weight g b

namespace Weights
variable {g h : G} {a b c d : Fˣ} (m : Weights P g a b)
include m

theorem mul (n : Weights P h c d) : Weights P (g*h) (a*c) (b*d) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro x
    rw [map_mul,MulAut.mul_apply,n.left.pos,m.left.pos,Units.val_mul,mul_assoc]
  · intro x
    rw [map_mul,MulAut.mul_apply,n.left.neg,m.left.neg,mul_comm a,mul_inv_rev,
      Units.val_mul,mul_assoc]
  · intro x
    rw [map_mul,MulAut.mul_apply,n.right.pos,m.right.pos,stretch_units]
  intro x
  rw [map_mul,MulAut.mul_apply,n.right.neg,m.right.neg,stretch_units,mul_comm b,mul_inv_rev]

theorem atA : Weights P (MulAut.conj P.A.s g) a⁻¹ (a*b) := by
  have t : Weights P (P.A.scale a⁻¹) ((a⁻¹)^2) a :=
    ⟨SimplyLaced.Weight.diagonal _ _,P.second_weight _⟩
  rw [m.left.through]
  simpa only [sq,mul_assoc,inv_mul_cancel,mul_one] using t.mul m

theorem atB [Finite F] :
    Weights P (MulAut.conj P.B.s g) (a * delta S b) b⁻¹ := by
  have t : Weights P (P.B.scale (b⁻¹ ^ 2)) (delta S b) (b⁻¹ ^ 2) := by
    refine ⟨?_,P.B.weights _⟩
    have e : (crossChar S (b⁻¹ ^ 2))⁻¹ = delta S b := by
      rw [inv_pow,map_inv,inv_inv,map_pow,cross_square]
    rw [←e]
    exact P.onA _
  rw [m.right.through,←map_inv,←map_mul,←sq,mul_comm a]
  simpa only [sq,mul_assoc,inv_mul_cancel,mul_one] using t.mul m

end Weights

theorem Link.characters (P : Link S G) (a b : Fˣ) : ∃ g : G, Weights P g a b := by
  let c := preimage S (a * b^2)
  have h := P.wtA (c*b⁻¹) c
  have v : (c*b⁻¹)^2 * (crossChar S c)⁻¹ = a := by
    rw [mul_pow,inv_pow,mul_right_comm,left_val,mul_inv_cancel_right]
  have e := P.wtB (c*b⁻¹) c
  rw [v] at h
  rw [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one] at e
  exact ⟨_,h,e⟩

end QIso.Supplement.Octagon
