import Supplement.RootTrace.Dual
import Supplement.RootTrace.Three
import Supplement.RootQuotient.Criterion

/-!
# The regular branch and triality

If the bracket of C and D is nonzero, the additive block is
D, E, Z. Its two shears are supplied by C and B. Unequal
root fields always belong to this branch in the cubic case.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open Multiplicative

variable [Algebra F K] {L : Edge F K} {C : Coroots L G}
variable {P : Coordinates K F G} {i : Bool}
namespace Apartment
variable (S : Apartment P)
include S
variable [Finite G]
variable [Finite F] [Finite K]

def regular (n : ¬ ∀ x y, Commute (P.C x) (P.D y)) : TraceRoots K F G :=
  TraceRoots.of_three P.D P.E P.Z P.D_plus P.E_plus P.Z_plus
    S.DE (fun x y => (S.ZD y x).symm) (S.bz_iff_ez.mp (S.bz_of_cd n))
    (fun e => one_ne_zero (P.Z_injective (e.trans P.init_Z.symm)))
    (by
      intro u
      obtain ⟨w,m⟩ := S.realize_trace n u
      exact ⟨P.C w,m,S.CE w,S.CZ w⟩)
    (fun u => ⟨P.B u,S.BD u,S.BE (S.bz_of_cd n) u,S.bz_of_cd n u⟩)
    (fun a => ⟨P.t 1 a,P.long_D a,P.long_E a,P.Z_weight 1 a⟩)

theorem triality_data (h : Nat.card K = Nat.card F ^ 3) : RootData K F G := by
  have j : Nat.card F < Nat.card K := by
    rw [h]
    exact lt_self_pow₀ (Finite.one_lt_card_iff_nontrivial.mpr inferInstance) (by decide)
  exact Or.inl ⟨Or.inr h,⟨S.regular (S.nonzero_cd j)⟩⟩

end Apartment

end QIso.Supplement.Hexagon
