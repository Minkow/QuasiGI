import Supplement.PlaneDesign.Normalizer

/-!
# Order from the three-transitive design

A faithful, even, triply transitive group preserving the
system on twenty-two letters has order 443520.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X] {S : Octads X 0}
variable [Finite X] [Finite G] [FaithfulSMul G X]

theorem Preserves.three (d : Preserves G S) (t : IsMultiplyPretransitive G X 3)
    (v : EvenAction G X) : Plane G X := by
  obtain ⟨m,e,y,_⟩ := d.multiplier t
  have k : m * Nat.card G = 887040 :=
    Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos 19) (e.trans (by decide))
  let P : Sylow 11 G := Classical.choice inferInstance
  let Q : Sylow 7 G := Classical.choice inferInstance
  have a := design_once P k y (by decide) (by decide) (by decide)
  have b := design_once Q k y (by decide) (by decide) (by decide)
  have r := dvd_of_mul_left_eq m k
  have u := d.plane_seven t v Q b r
  have w := d.plane_eleven t v P Q a u r
  have n := multiplier_two y (residue P) (by
    rw [←w,P.toSubgroup.normalizer.index_mul_card,k])
  have ne := exclude_small Q b u
  refine ⟨S.size,?_,t⟩
  rcases n with rfl|rfl <;> omega

end QIso.Supplement.Witt
