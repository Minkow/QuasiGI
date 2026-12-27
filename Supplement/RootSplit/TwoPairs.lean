import Supplement.RootSplit.Scalars
import Supplement.RootTrace.Block

/-!
# The four commuting coordinates

The decomposition into the two pairs (E,Z) and (C,D) uses
both vanishing hypotheses. No assumption about commutation
of the two acting simple root groups is needed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open Multiplicative

variable {P : Coordinates F F G}
namespace Apartment
variable (S : Apartment P)
include S
variable [Finite G]
variable [Finite F]

theorem both (cd : ∀ x y, Commute (P.C x) (P.D y))
    (ez : ∀ x y, Commute (P.E x) (P.Z y)) :
    SumLaw (fun v : Four F => P.E v.1.1 * P.Z v.1.2 * (P.C v.2.1 * P.D v.2.2)) := by
  have a : SumLaw P.E := P.E_plus
  have b : SumLaw P.C := P.C_plus
  apply (a.pair P.Z_plus ez).pair (b.pair P.D_plus cd)
  intro v w
  exact ((S.CE _ _).symm.mul_right (S.DE _ _).symm).mul_left
    ((S.CZ _ _).symm.mul_right (S.ZD _ _))

theorem act_B (bz : ∀ x y, Commute (P.B x) (P.Z y)) (u x y z t : F) :
    MulAut.conj (P.B u) (P.E x * P.Z y * (P.C z * P.D t)) =
      P.E x * P.Z (y+u*x) * (P.C z * P.D t) := by
  rw [map_mul,map_mul,map_mul,S.move_E bz,
    show MulAut.conj (P.B u) (P.Z y) = P.Z y from (bz _ _).mul_inv_cancel,
    show MulAut.conj (P.B u) (P.C z) = P.C z from (S.BC _ _).mul_inv_cancel,
    show MulAut.conj (P.B u) (P.D t) = P.D t from (S.BD _ _).mul_inv_cancel,
    add_comm,P.Z_plus,mul_assoc (P.E x) (P.Z (u*x))]

theorem act_A (cube : ∀ x, P.down x = x^3) (cd : ∀ x y, Commute (P.C x) (P.D y))
    (u x y z t : F) :
    MulAut.conj (P.A u) (P.E z * P.Z t * (P.C x * P.D y)) =
      P.E z * P.Z t * (P.C x * P.D (y+u*x)) := by
  have a := S.cd_iff_ad.mp cd
  rw [map_mul,map_mul,map_mul,
    show MulAut.conj (P.A u) (P.E z) = P.E z from (S.EA _ _).symm.mul_inv_cancel,
    show MulAut.conj (P.A u) (P.Z t) = P.Z t from (S.AZ _ _).mul_inv_cancel,
    SumLaw.conj (S.AC cube a u x) (cd _ _),
    show MulAut.conj (P.A u) (P.D y) = P.D y from (a _ _).mul_inv_cancel,
    add_comm,P.D_plus,mul_assoc (P.C x) (P.D (u*x))]

end Apartment

end QIso.Supplement.Hexagon
