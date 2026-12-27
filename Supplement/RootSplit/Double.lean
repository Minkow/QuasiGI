import Supplement.RootSplit.TwoPairs

/-!
# The two independent directions

Each coroot may move the source of the other shear,
but it fixes the other target pointwise.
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
variable (S : Apartment P) (cube : ∀ x, P.down x = x^3)
include S
include cube
variable [Finite F] [Finite G]

def doubled (cd : ∀ x y, Commute (P.C x) (P.D y))
    (ez : ∀ x y, Commute (P.E x) (P.Z y)) : DoubleRoots F G where
  block := (S.both cd ez).block
  long := {
    weight := fun a => a
    nonzero := by
      change P.E 0 * P.Z 1 * (P.C 0 * P.D 0) ≠ 1
      rw [P.init_E,P.init_C,P.init_D,one_mul,one_mul,mul_one]
      exact fun e => one_ne_zero (P.Z_injective (e.trans P.init_Z.symm))
    shear := fun u => ⟨P.B u,S.act_B (S.bz_iff_ez.mpr ez) u⟩
    diagonal := by
      intro a
      refine ⟨P.t 1 a,?_⟩
      intro x y z t
      change MulAut.conj (P.t 1 a) (P.E x * P.Z y * (P.C z * P.D t)) =
        P.E (↑a⁻¹*x) * P.Z (a*y) * (P.C (a*z) * P.D t)
      rw [map_mul,map_mul,map_mul,P.long_E,P.Z_weight,S.long_split,P.long_D] }
  short := {
    weight := fun a => (a:F)^3
    nonzero := by
      change P.E 0 * P.Z 0 * (P.C 0 * P.D 1) ≠ 1
      rw [P.init_E,P.init_C,P.init_Z,one_mul,one_mul,one_mul]
      exact fun e => one_ne_zero (P.D_injective (e.trans P.init_D.symm))
    shear := fun u => ⟨P.A u,S.act_A cube cd u⟩
    diagonal := by
      intro a
      refine ⟨P.t a 1,?_⟩
      intro x y z t
      change MulAut.conj (P.t a 1) (P.E z * P.Z t * (P.C x * P.D y)) =
        P.E ((a:F)^3*z) * P.Z t * (P.C (↑a⁻¹*x) * P.D (a*y))
      rw [map_mul,map_mul,map_mul,split_E cube,P.fixed_Z,S.split_C cube,S.split_D cube] }

end Apartment

end QIso.Supplement.Hexagon
