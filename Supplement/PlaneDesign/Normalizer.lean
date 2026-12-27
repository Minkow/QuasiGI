import Supplement.PlaneDesign.Odd
import Supplement.PlaneDesign.Multiplier

/-!
# Normalizers before the acting group order is known

After removing the two-parts, the permutation normalizers
and group-order divisors leave 63 and 55. Transfer forces
the order 55 without using the asserted group order.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X] {S : Octads X 0}
variable [Finite X] [Finite G] [FaithfulSMul G X]

namespace Preserves
variable (d : Preserves G S) (t : IsMultiplyPretransitive G X 3)
  (v : EvenAction G X)
include d t v

theorem plane_seven (P : Sylow 7 G) (a : Nat.card P = 7) (r : Nat.card G ∣ 887040) :
    Nat.card P.toSubgroup.normalizer ∣ 63 := by
  have f : Nat.card (Fix P.toSubgroup X) = 1 := d.plane_fixed t a (by decide)
  have o := d.odd_normalizer v a le_rfl f.le
  have m := (Nat.prime_two.coprime_iff_not_dvd.mpr o).symm
  obtain ⟨k,_,h,y⟩ := divisor X a
  rw [f,S.size] at h
  rw [f,show k = 3 by omega] at y
  have z : Nat.card P.toSubgroup.normalizer ∣ 4 * 63 :=
    Nat.dvd_gcd y (P.toSubgroup.normalizer.card_subgroup_dvd_card.trans r)
  exact (m.pow_right 2).dvd_of_dvd_mul_left z

theorem plane_eleven (P : Sylow 11 G) (Q : Sylow 7 G) (a : Nat.card P = 11)
    (b : Nat.card Q.toSubgroup.normalizer ∣ 63) (r : Nat.card G ∣ 887040) :
    Nat.card P.toSubgroup.normalizer = 55 := by
  have f : Nat.card (Fix P.toSubgroup X) = 0 := d.plane_fixed t a (by decide)
  have o := d.odd_normalizer v a (by decide) (by omega)
  have m := (Nat.prime_two.coprime_iff_not_dvd.mpr o).symm
  obtain ⟨k,_,h,y⟩ := divisor X a
  rw [f,S.size] at h
  rw [f,show k = 2 by omega] at y
  have z : Nat.card P.toSubgroup.normalizer ∣ 4 * 55 :=
    Nat.dvd_gcd y (P.toSubgroup.normalizer.card_subgroup_dvd_card.trans r)
  exact unchanged P Q a (fun u => (by decide : ¬11 ∣ 63) (u.trans b))
    ((m.pow_right 2).dvd_of_dvd_mul_left z) (by decide : Nat.Prime 5)

end Preserves

end QIso.Supplement.Witt
