import Supplement.WittAction.Action

/-!
# Fixed points for three prime orders

An element of order seven or eleven cannot fix a determining
tuple. The orbit congruence gives the exact number of fixed
letters, including in every subgroup of the acting group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X]
variable {p : ℕ} [Fact p.Prime]

theorem fix_image {K : Subgroup G} (H : Subgroup K) :
    Fix H X = Fix (H.map K.subtype) X := by
  ext x
  constructor
  · intro v
    rintro ⟨_,g,c,rfl⟩
    exact v ⟨g,c⟩
  intro m y
  exact m ⟨_,mem_map_of_mem _ y.property⟩

namespace Action
variable (D : Action G X)
include D
variable [Finite X] {H : Subgroup G}

theorem fixed_small (h : Nat.card H = p) (l : ¬ p ∣ 48) :
    Nat.card (Fix H X) < Nat.card X - 19 ∧
    Nat.card X ≡ Nat.card (Fix H X) [MOD p] := by
  refine ⟨?_,(IsPGroup.of_card (p := p) (n := 1)
    (by rw [pow_one]; exact h)).card_modEq_card_fixedPoints X⟩
  by_contra! e
  rw [Nat.card_coe_set_eq] at e
  obtain ⟨s,m,d⟩ := Set.exists_subset_card_eq e
  have v : H ≤ fixingSubgroup G s := fun g u x => (m x.property) ⟨g,u⟩
  have a := card_dvd_of_le v
  rw [h,D.fixing d] at a
  exact l a

theorem seven (h : Nat.card H = 7) : Nat.card (Fix H X) + 21 = Nat.card X := by
  obtain ⟨b,t⟩ := D.fixed_small h (by decide)
  have v := D.size
  unfold Nat.ModEq at t
  omega

theorem eleven (h : Nat.card H = 11) : Nat.card (Fix H X) = Nat.card X - 22 := by
  obtain ⟨b,t⟩ := D.fixed_small h (by decide)
  have v := D.size
  unfold Nat.ModEq at t
  omega

end Action

end QIso.Supplement.Witt
