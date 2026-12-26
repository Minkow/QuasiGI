import Supplement.Unital.Pairing

/-!
# A lower bound for a permutation orbit

Let C be central of order r and the whole group have order r cubed.
A nontrivial character supported at a point gives at least r distinct
C-orbits inside its orbit under the whole group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Unital
open Subgroup MulAction Index
universe u v w
variable {G : Type v} [Group G] {C : Subgroup G} {Z : Type u} [CommGroup Z]

namespace Pairing
variable (a : Pairing C) [Finite G] [Finite Z]
attribute [local instance] Index.finiteHom
include a

theorem index_bound (H : Subgroup G) (c : PrimeLine Z)
    {χ : C →* Z} (n : χ ≠ 1) (m : H.subgroupOf C ≤ χ.ker) :
    Nat.card G ≤ Nat.card C * (H ⊔ C).index ^ 2 := by
  let D := H ⊔ C
  let f (g : D) : Characters Z D := ⟨_,a.isotropic H m g.property⟩
  have k : Nat.card D ≤ Nat.card (Characters Z D) * Nat.card C := by
    apply label_count C Subtype.val Subtype.val_injective f
    intro x y h
    have e : a.form χ x.val = a.form χ y.val := congrArg Subtype.val h
    apply a.radical n
    rw [MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel]
  have t := k.trans (Nat.mul_le_mul_right _ (character_count c D))
  rw [←D.card_mul_index,sq,←mul_assoc,mul_comm (Nat.card C)]
  exact Nat.mul_le_mul_right _ t

theorem orbit_bound {r : ℕ} (e : Nat.card G = r^3) (o : Nat.card C = r)
    (H : Subgroup G) (c : PrimeLine Z) {χ : C →* Z} (n : χ ≠ 1)
    (m : H.subgroupOf C ≤ χ.ker) : r * (H.subgroupOf C).index ≤ H.index := by
  have b := a.index_bound H c n m
  rw [e,o,show r^3 = r*r^2 by ring] at b
  have h := Nat.le_of_mul_le_mul_left b (o ▸ Nat.card_pos (α := C))
  have l : r ≤ (H ⊔ C).index := by
    by_contra! k
    exact (not_lt_of_ge h) (Nat.pow_lt_pow_left k (by decide))
  have u : (H.subgroupOf C).index ≤ H.relIndex (H ⊔ C) :=
    Subgroup.relIndex_le_of_le_right le_sup_right (H.subgroupOf (H ⊔ C)).index_ne_zero_of_finite
  rw [mul_comm]
  exact (Nat.mul_le_mul u l).trans_eq (Subgroup.relIndex_mul_index le_sup_left)

end Pairing

end QIso.Supplement.Unital
