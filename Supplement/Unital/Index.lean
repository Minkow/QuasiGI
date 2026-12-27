import Supplement.Unital.Pairing

/-!
# A lower bound for a permutation orbit

Let the exceptional subgroup R have index at least r squared.
A nontrivial character supported at a point gives at least r distinct
L-orbits inside its orbit under the whole group for any central L.
The commutator character is still taken on C, even when L is larger.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Unital
open Subgroup MulAction Index
universe u v w
variable {G : Type v} [Group G] {C : Subgroup G} {Z : Type u} [CommGroup Z]

namespace Pairing
variable {R : Subgroup G} (a : Pairing C R) [Finite G] [Finite Z]
attribute [local instance] Index.finiteHom
include a

theorem index_bound_over (H : Subgroup G) {L : Subgroup G} (l₀ : L ≤ center G) (c : PrimeLine Z)
    {χ : C →* Z} (n : χ ≠ 1) (m : H.subgroupOf C ≤ χ.ker) :
    Nat.card G ≤ Nat.card R * (H ⊔ L).index ^ 2 := by
  let D := H ⊔ L
  let f (g : D) : Characters Z D := ⟨_,a.isotropic_over H l₀ m g.property⟩
  have k : Nat.card D ≤ Nat.card (Characters Z D) * Nat.card R := by
    apply label_count R Subtype.val Subtype.val_injective f
    intro x y h
    have e : a.form χ x.val = a.form χ y.val := congrArg Subtype.val h
    apply a.radical n
    rw [MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel]
  have t := k.trans (Nat.mul_le_mul_right _ (character_count c D))
  rw [←D.card_mul_index,sq,←mul_assoc,mul_comm (Nat.card R)]
  exact Nat.mul_le_mul_right _ t

theorem index_bound (H : Subgroup G) (c : PrimeLine Z)
    {χ : C →* Z} (n : χ ≠ 1) (m : H.subgroupOf C ≤ χ.ker) :
    Nat.card G ≤ Nat.card R * (H ⊔ C).index ^ 2 :=
  a.index_bound_over H a.central c n m

theorem orbit_bound_over {L : Subgroup G} (l₀ : L ≤ center G) {r : ℕ} (e : Nat.card R * r^2 ≤ Nat.card G)
    (H : Subgroup G) (c : PrimeLine Z) {χ : C →* Z} (n : χ ≠ 1)
    (m : H.subgroupOf C ≤ χ.ker) : r * (H.subgroupOf L).index ≤ H.index := by
  have b := e.trans (a.index_bound_over H l₀ c n m)
  have h := Nat.le_of_mul_le_mul_left b (Nat.card_pos (α := R))
  have l : r ≤ (H ⊔ L).index := by
    by_contra! k
    exact (not_lt_of_ge h) (Nat.pow_lt_pow_left k (by decide))
  have u : (H.subgroupOf L).index ≤ H.relIndex (H ⊔ L) :=
    Subgroup.relIndex_le_of_le_right le_sup_right (H.subgroupOf (H ⊔ L)).index_ne_zero_of_finite
  rw [mul_comm]
  exact (Nat.mul_le_mul u l).trans_eq (Subgroup.relIndex_mul_index le_sup_left)

theorem orbit_bound {r : ℕ} (e : Nat.card R * r^2 ≤ Nat.card G)
    (H : Subgroup G) (c : PrimeLine Z) {χ : C →* Z} (n : χ ≠ 1)
    (m : H.subgroupOf C ≤ χ.ker) : r * (H.subgroupOf C).index ≤ H.index :=
  a.orbit_bound_over a.central e H c n m

end Pairing

end QIso.Supplement.Unital
