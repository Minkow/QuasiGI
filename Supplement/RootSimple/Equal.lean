import Supplement.RootSimple.Span

/-!
# Faithful simple-root scaling in characteristic two

A reflection cannot centralize the image of a nontrivial
short root group. It inverts the simple character and some
nonzero scalar differs from its inverse.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open MulAction

variable [Algebra F K] {L : Edge F K} {C : Coroots L G}
variable {H : Type v} [Group H]
variable {P : Coordinates K F G} {π : G →* H}
namespace Apartment
variable (S : Apartment P)
include S

omit S [Algebra F K] in
theorem vanish_scale {A : Axis K G} {x y : K} (n : x ≠ y)
    (h : ∀ z, π (A.X (x*z)) = π (A.X (y*z))) (u : K) : π (A.X u) = 1 := by
  let z := u/(x-y)
  have e : x*z = u+y*z := by
    apply sub_eq_iff_eq_add.mp
    rw [←sub_mul]
    exact mul_div_cancel₀ _ (sub_ne_zero.mpr n)
  have t := h z
  rw [e,A.plus,map_mul] at t
  exact mul_right_cancel (t.trans (one_mul _).symm)

theorem reciprocal {k : Kˣ}
    (c : ∀ x, π (MulAut.conj P.short.s (P.A x)) = π (P.A x)) (x : K) :
    π (P.A (↑k⁻¹*x)) = π (P.A (↑k*x)) := by
  obtain ⟨a,b,m,_⟩ := S.independent k 1
  have h : (P.lift b/a)^2/P.lift b = k⁻¹ := by
    rw [←m,div_pow,div_right_comm,sq (P.lift b),mul_div_cancel_right,inv_div]
  have u := congrArg π (Coordinates.cross (P.first a b) (P.A x))
  change π (MulAut.conj (P.t (P.lift b/a) b) (MulAut.conj P.short.s (P.A x))) =
    π (MulAut.conj P.short.s (MulAut.conj (P.t a b) (P.A x))) at u
  rw [apply_conj,c,←apply_conj,Coordinates.A,P.short_weight,P.short_weight,h,m] at u
  exact u.trans (c _)

theorem short_zero [Finite K] [CharP F 2]
    (c : ∀ x, π (MulAut.conj P.short.s (P.A x)) = π (P.A x)) :
    ∀ x, π (P.A x) = 1 := by
  letI := Gallery.extend_char F K 2
  have s := S.large
  letI : Nontrivial Kˣ := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_units]; omega)
  obtain ⟨k,m⟩ := exists_ne (1 : Kˣ)
  have d : (↑k⁻¹:K) ≠ (k:K) := by
    intro e
    have v : (k:K)^2 = 1 := by
      calc
        _ = (↑k⁻¹:K)*k := by rw [e,sq]
        _ = 1 := by rw [←Units.val_mul,inv_mul_cancel,Units.val_one]
    rcases sq_eq_one_iff.mp v with r|r
    · exact m (Units.ext r)
    rw [CharTwo.neg_eq] at r
    exact m (Units.ext r)
  exact vanish_scale (A := P.short) d (S.reciprocal c)

end Apartment

end QIso.Supplement.Hexagon
