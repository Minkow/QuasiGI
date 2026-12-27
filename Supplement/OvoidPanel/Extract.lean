import Supplement.OvoidPanel.Diagonal

/-!
# Separating the torus and a translation

A fourth root of the chosen primitive element allows the first
generator to involve a translation of order four. The second
generator then yields a nonzero entry of the linear root.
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

def first (b : Fˣ) := P.oneSide b * P.B.X (1,0)
def second := P.A.X 1 * P.n

theorem fourth (b : Fˣ) [Finite F] : P.first b ^ 4 = P.oneSide (b^4) := by
  have m : P.B.X (1,0) ^ 4 = 1 := by
    rw [show 4 = 2*2 from rfl,pow_mul,sq,sq,P.B.square,P.B.square]
    simp only [wt_zero]
    exact P.B.zero
  rw [first,(P.stays b (x := P.B.X (1,0)) ⟨_,rfl⟩).mul_pow,m,mul_one,map_pow]

variable [Finite F] {H : Subgroup G}

theorem separate {b : Fˣ} (k : ∀ a, a ∈ Submonoid.powers (b^4)) (f : P.first b ∈ H) :
    (∀ a, P.oneSide a ∈ H) ∧ P.B.X (1,0) ∈ H := by
  have u := H.pow_mem f 4
  rw [P.fourth] at u
  have t (a : Fˣ) : P.oneSide a ∈ H := by
    obtain ⟨m,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (k a)
    rw [map_pow]
    exact H.pow_mem u _
  exact ⟨t,by simpa only [first,inv_mul_cancel_left] using H.mul_mem (H.inv_mem (t b)) f⟩

theorem conjugate (a : Fˣ) :
    MulAut.conj P.second (P.oneSide a) =
      P.A.X (1-↑(a⁻¹)) * (P.A.scale a⁻¹ * P.oneSide a) := by
  rw [second,map_mul,MulAut.mul_apply,P.rotated,MulAut.conj_apply,P.A.sub]
  have h := (P.reflect a).pos 1
  rw [MulAut.conj_apply,mul_one] at h
  rw [←h]
  generalize P.A.scale a⁻¹ * P.oneSide a = d
  rw [mul_inv_rev,mul_inv_rev,inv_inv,←mul_assoc,←mul_assoc,inv_mul_cancel_right]

theorem extract {a : Fˣ} (t : P.oneSide a ∈ H) (g : P.second ∈ H) :
    P.A.X ((↑a : F)*(1-↑(a⁻¹))-(1-↑(a⁻¹))) ∈ H := by
  have e : MulAut.conj P.second (P.oneSide a) ∈ H :=
    H.mul_mem (H.mul_mem g t) (H.inv_mem g)
  rw [P.conjugate] at e
  have d := H.mul_mem (H.mul_mem (H.mul_mem t e) (H.inv_mem t)) (H.inv_mem e)
  rw [←MulAut.conj_apply,map_mul,(P.acts a).pos] at d
  have h : MulAut.conj (P.oneSide a) (P.A.scale a⁻¹ * P.oneSide a) =
      P.A.scale a⁻¹ * P.oneSide a := by
    rw [map_mul,(P.acts a).central,MulAut.conj_apply,mul_inv_cancel_right]
  rw [h,mul_inv_rev,←mul_assoc,mul_inv_cancel_right,←P.A.sub] at d
  exact d

end Link

end QIso.Supplement.Octagon
