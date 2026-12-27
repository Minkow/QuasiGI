import Supplement.Amplification.Index

/-!
# Adding commuting central coordinates

Passing to a direct product with an abelian group leaves the index
of the exceptional subgroup unchanged. This allows the two maps to
the ambient group to have overlapping images.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Supplement
open Subgroup Index MulAction Shears
universe u v w t s
variable {G : Type v} [Group G] {C R : Subgroup G} {X : Type w}
  {Z : Type t} [CommGroup Z]

namespace Unital.Pairing

variable (a : Unital.Pairing C R) (A : Type u) [CommGroup A]

include a in
theorem extend : Unital.Pairing (C.prod (⊥ : Subgroup A)) (R.prod ⊤) := by
  constructor
  · rintro ⟨x,b⟩ ⟨h,_⟩
    apply Subgroup.mem_center_iff.mpr
    rintro ⟨y,c⟩
    exact Prod.ext (Subgroup.mem_center_iff.mp (a.central h) y) (mul_comm c b)
  · rintro ⟨x,b⟩ ⟨y,c⟩
    exact ⟨a.inside x y,show ⁅b,c⁆ = 1 from
      commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)⟩
  rintro ⟨x,b⟩ hx ⟨z,c⟩ ⟨hz,hc⟩
  obtain ⟨y,e⟩ := a.onto (g := x) (fun h => hx ⟨h,mem_top _⟩) z hz
  exact ⟨(y,1),Prod.ext e ((commutatorElement_eq_one_iff_mul_comm.mpr
    (mul_comm (1 : A) b)).trans (show c = 1 from hc).symm)⟩

theorem extend_bound {r : ℕ} (e : Nat.card R * r^2 ≤ Nat.card G) :
    Nat.card (R.prod (⊤ : Subgroup A)) * r^2 ≤ Nat.card (G × A) := by
  rw [Nat.card_congr (R.prodEquiv (⊤ : Subgroup A)).toEquiv,Nat.card_prod,
    Nat.card_prod,card_top,mul_right_comm]
  exact Nat.mul_le_mul_right _ e

theorem right_central :
    (MonoidHom.inr G A).range ≤ center (G × A) := by
  rintro _ ⟨b,rfl⟩
  apply Subgroup.mem_center_iff.mpr
  rintro ⟨x,c⟩
  exact Prod.ext ((mul_one x).trans (one_mul x).symm) (mul_comm c b)

end Unital.Pairing

end QIso.Supplement
