import Supplement.Gallery.Bands
import Supplement.Gallery.Size
import Mathlib.Tactic.Linarith

/-!
# Order from the positive coordinates

Writing k and q for the field sizes, the torus contributes
(k-1)(q-1). The paired galleries and the unipotent order give
a bound of (kq)^7, uniform in both orientations.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup MulAction
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
variable [Algebra F K] {L : Edge F K} {C : Coroots L G}

namespace Gallery
variable (D : Gallery C) [Finite G]

omit [Finite G] in
theorem polynomial (k q : ℕ) (a : 1 ≤ k) (b : 1 ≤ q) :
    ((1+k)*(1+q)*(1+k*q+(k*q)^2))*((k*q)^3*((k-1)*(q-1))) ≤ (k*q)^7 := by
  have d : 1 ≤ k*q := Nat.mul_pos a b
  have e : (1+k)*(1+q)*((k-1)*(q-1)) ≤ (k*q-1)^2 := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le a
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le b
    rw [show (1+x)*(1+y)-1=x+y+x*y by
      rw [show (1+x)*(1+y)=1+(x+y+x*y) by ring,Nat.add_sub_cancel_left],
      Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
    nlinarith [sq_nonneg ((x:ℤ)-y)]
  have f : (k*q-1)^2*(1+k*q+(k*q)^2) ≤ (k*q)^4 := by
    obtain ⟨r,h⟩ := Nat.exists_eq_add_of_le d
    rw [h,Nat.add_sub_cancel_left]
    nlinarith [Nat.zero_le (r^3)]
  calc
    _ = ((1+k)*(1+q)*((k-1)*(q-1)))*(1+k*q+(k*q)^2)*(k*q)^3 := by ring
    _ ≤ (k*q)^4 * (k*q)^3 := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ e).trans f)
    _ = _ := by rw [←pow_add]

variable [Finite K] [Finite F]

theorem borel_size : Nat.card D.B ≤
    (Nat.card K * Nat.card F)^3 * ((Nat.card K-1)*(Nat.card F-1)) := by
  let f (p : D.U × (Kˣ × Fˣ)) : D.B :=
    ⟨p.1.val*C.t p.2,D.B.mul_mem (D.u_le p.1.property) (D.t_le ⟨_,rfl⟩)⟩
  have s : Function.Surjective f := by
    rintro ⟨x,m⟩
    obtain ⟨u,k,_,⟨a,rfl⟩,rfl⟩ := D.decomp m
    exact ⟨(⟨u,k⟩,a),rfl⟩
  apply (Nat.card_le_card_of_surjective f s).trans
  rw [Nat.card_prod,Nat.card_prod,Nat.card_units,Nat.card_units]
  exact Nat.mul_le_mul_right _ D.size

include D in
theorem order : Nat.card G ≤ (Nat.card K * Nat.card F)^7 :=
  D.atlas_size.trans ((Nat.mul_le_mul_left _ D.borel_size).trans
    (polynomial _ _ Nat.card_pos Nat.card_pos))

end Gallery

end QIso.Supplement.Hexagon
