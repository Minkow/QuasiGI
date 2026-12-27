import Supplement.RootBrackets.Product

/-!
# Changing the D-coordinate with the highest root fixed

The map δ(a) = ι(N(a))/a² is a permutation of the
nonzero short parameters. Its norm is N(a). This also
controls its kernel in characteristic two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open Multiplicative

namespace Coordinates
variable (P : Coordinates K F G)

def ratio : Kˣ →* Kˣ := (P.lift.comp P.down) / powMonoidHom 2

theorem ratio_val (a : Kˣ) : P.ratio a = P.lift (P.down a)/a^2 := rfl

theorem N_ratio (a : Kˣ) : P.down (P.ratio a) = P.down a := by
  rw [P.ratio_val,map_div,P.cube,map_pow,pow_succ',mul_div_cancel_right]

theorem fixed_Z (a : Kˣ) (x : F) : MulAut.conj (P.t a 1) (P.Z x) = P.Z x := by
  rw [P.Z_weight,Units.val_one,one_mul]

theorem paired_C (a : Kˣ) (x : K) :
    MulAut.conj (P.t a 1) (P.C x) = P.C (↑(P.ratio a)⁻¹*x) := by
  rw [P.C_weight,P.ratio_val,div_one,inv_div]

theorem paired_D (a : Kˣ) (x : K) :
    MulAut.conj (P.t a 1) (P.D x) = P.D (↑(P.ratio a)*x) := P.D_weight a 1 x

end Coordinates

variable [Algebra F K] {L : Edge F K} {C : Coroots L G}
variable {P : Coordinates K F G} {i : Bool}
namespace Apartment
variable (S : Apartment P)
include S

theorem ratio_eq_one {a : Kˣ} (u : P.ratio a = 1) : a = 1 := by
  have k : P.down a = 1 := by rw [←P.N_ratio,u,map_one]
  rw [P.ratio_val,k,map_one,div_eq_one] at u
  have v : (a : K)^2 = 1 := by rw [←Units.val_pow_eq_pow_val,←u,Units.val_one]
  rcases sq_eq_one_iff.mp v with r|r
  · exact Units.ext r
  have l : a = -1 := Units.ext r
  rw [l,S.sign] at k
  have w := congrArg P.lift k
  have e : P.lift (-1) = -1 := Units.ext (by rw [S.included,Units.val_neg,Units.val_neg,
    Units.val_one,Units.val_one,map_neg,map_one])
  rwa [e,map_one,←l] at w

theorem ratio_onto [Finite K] : Function.Surjective P.ratio := by
  apply Finite.surjective_of_injective
  intro a b h
  exact div_eq_one.mp (S.ratio_eq_one (by rw [map_div,h,div_self']))

end Apartment

end QIso.Supplement.Hexagon
