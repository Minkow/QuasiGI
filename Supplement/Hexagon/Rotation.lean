import Supplement.Hexagon.Pinning

/-!
# Separating the two components of the generators

Take a torus element centralizing the second simple root group,
multiplied by a second-root element. Raising to the first field
order recovers the torus element. Conjugate it by the second
generator and commute once more to obtain a first-root element.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]

variable [Algebra F K]

namespace Pinning
variable (P : Pinning K F G) (a : Kˣ)

def torus := P.d (a,1)
def first := P.torus a * P.right.X 1
def second := P.left.X 1 * P.n

theorem commute : Commute (P.torus a) (P.right.X 1) := by
  apply mul_inv_eq_iff_eq_mul.mp
  simpa [torus,MulAut.conj_apply] using P.right_weight (a,1) 1

theorem power [Finite K] : P.first a ^ Nat.card K = P.torus a := by
  have z : (Nat.card K : F) = 0 := by
    apply (algebraMap F K).injective
    letI := Fintype.ofFinite K
    rw [map_natCast,map_zero,Nat.card_eq_fintype_card,Nat.cast_card_eq_zero]
  have m : P.torus a ^ Nat.card Kˣ = 1 := by
    unfold torus
    rw [←map_pow]
    change P.d (a ^ Nat.card Kˣ, (1 : Fˣ) ^ Nat.card Kˣ) = 1
    rw [pow_card_eq_one',one_pow]
    exact map_one _
  have r : P.torus a ^ Nat.card K = P.torus a := by
    nth_rw 1 [←Nat.sub_add_cancel (show 1 ≤ Nat.card K from Nat.card_pos)]
    rw [←Nat.card_units,pow_succ,m,one_mul]
  rw [first,(P.commute a).mul_pow,r,P.right.pow,z,P.right.zero,mul_one]

theorem conjugate : MulAut.conj P.second (P.torus a) =
    P.left.X (1-(↑(a⁻¹) : K)) * P.d (a⁻¹,norm F a) := by
  rw [second,map_mul,MulAut.mul_apply,torus,P.rotate,MulAut.conj_apply,P.left.sub]
  have h := P.left_weight (a⁻¹,norm F a) 1
  simp only [MulAut.conj_apply,mul_one] at h
  rw [←h,mul_inv_rev,mul_inv_rev,inv_inv,←mul_assoc,←mul_assoc,inv_mul_cancel_right]

theorem extract {H : Subgroup G} (t : P.torus a ∈ H) (g : P.second ∈ H) :
    P.left.X ((↑a : K)*(1-↑(a⁻¹))-(1-↑(a⁻¹))) ∈ H := by
  have e : MulAut.conj P.second (P.torus a) ∈ H :=
    H.mul_mem (H.mul_mem g t) (H.inv_mem g)
  rw [P.conjugate] at e
  have k := H.mul_mem (H.mul_mem (H.mul_mem t e) (H.inv_mem t)) (H.inv_mem e)
  rw [←MulAut.conj_apply,map_mul,torus,P.left_weight] at k
  have j : MulAut.conj (P.d (a,1)) (P.d (a⁻¹,norm F a)) = P.d (a⁻¹,norm F a) := by
    rw [MulAut.conj_apply,←map_mul,mul_comm,map_mul,mul_inv_cancel_right]
  rw [j,mul_inv_rev,←mul_assoc,mul_inv_cancel_right,←P.left.sub] at k
  exact k

end Pinning

end QIso.Supplement.Hexagon
