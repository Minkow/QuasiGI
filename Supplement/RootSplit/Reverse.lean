import Supplement.RootSplit.Reciprocal
import Supplement.RootTrace.Three

/-!
# The second three-coordinate action

When C and D commute but E and Z do not, cubing is
additive. The block is Z(x³), C(y), D(z) and the acting
root groups are E and A.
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

def reversed (cd : ∀ x y, Commute (P.C x) (P.D y))
    (n : ¬ ∀ x y, Commute (P.E x) (P.Z y)) : TraceRoots F F G :=
  TraceRoots.of_three (fun x : F => P.Z (x^3)) P.C P.D
    (by
      have a := S.additive_of_cd cd
      intro x y
      change P.Z ((x+y)^3) = P.Z (x^3) * P.Z (y^3)
      rw [←split_norm cube,a x y,split_norm cube,split_norm cube,P.Z_plus])
    P.C_plus P.D_plus
    (fun x y => (S.CZ y _).symm) (fun x y => S.ZD _ y) cd
    (fun e => one_ne_zero (P.D_injective (e.trans P.init_D.symm)))
    (by
      intro u
      obtain ⟨w,h⟩ := S.reversed_shear cube cd n u
      exact ⟨P.E w,fun x => by rw [Algebra.trace_self_apply]; exact h x,
        fun y => (S.CE y w).symm,fun z => (S.DE z w).symm⟩)
    (fun u => ⟨P.A u,fun x => S.AZ u _,S.AC cube (S.cd_iff_ad.mp cd) u,S.cd_iff_ad.mp cd u⟩)
    (fun a => ⟨P.t a 1,fun x => P.fixed_Z a _,S.split_C cube a,S.split_D cube a 1⟩)

end Apartment

end QIso.Supplement.Hexagon
