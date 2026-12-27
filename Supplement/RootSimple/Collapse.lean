import Supplement.RootSimple.Span

/-!
# Eliminating the long root in characteristic two

If the short reflection has the image of its unit element,
E and B have equal images. If the long reflection does,
it acts on E both as the reflection and as the shear.
Either comparison kills B.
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
variable [Finite G] [Finite K] [Finite F] [CharP F 2]

omit S [Finite G] [Finite K] [Finite F] [CharP F 2] [Algebra F K] in
theorem kill_E {y : F} (h : π (P.E y) = 1) : π (P.B y) = 1 := by
  rw [Coordinates.E,apply_conj] at h
  exact (MulAut.conj (π P.short.s)).injective (h.trans (map_one _).symm)

theorem from_short (h : π P.short.s = π (P.A 1)) (y : F) : π (P.B y) = 1 := by
  have q : π (P.E y) = π (P.B y) := by
    apply (MulAut.conj (π (P.A 1))).injective
    have u := ((S.EA y 1).symm.map π).mul_inv_cancel
    exact u.trans (by rw [←h,←apply_conj]; rfl)
  have k := congrArg π (S.BE S.bz_of_two 1 y)
  rw [map_commutatorElement,q,one_mul] at k
  have c : Commute (P.B 1) (P.B y) := by
    change P.long.X 1 * P.long.X y = P.long.X y * P.long.X 1
    rw [←P.long.plus,←P.long.plus,add_comm]
  have z : π (P.Z y) = 1 := k.symm.trans (commutatorElement_eq_one_iff_commute.mpr (c.map π))
  rw [Coordinates.Z,apply_conj] at z
  exact kill_E ((MulAut.conj (π P.long.s)).injective (z.trans (map_one _).symm))

theorem from_long (h : π P.long.s = π (P.B 1)) (y : F) : π (P.B y) = 1 := by
  have k := congrArg π (S.BE S.bz_of_two 1 y)
  rw [one_mul,Coordinates.Z,apply_conj,h,map_commutatorElement,MulAut.conj_apply,
    commutatorElement_def] at k
  apply kill_E
  exact inv_eq_one.mp (mul_left_cancel (k.trans (mul_one _).symm))

end Apartment

end QIso.Supplement.Hexagon
