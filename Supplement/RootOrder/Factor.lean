import Supplement.RootOrder.Product

/-!
# Equality forces factorization

Multiply the order of a tail by all the preceding root
orders. Each step gives a weak decrease. The divisibility
hypothesis makes the initial value at most the final value.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open MulAction

variable [Algebra F K] {L : Edge F K} {C : Coroots L G}
namespace PositiveOrder
variable (P : PositiveOrder C) [Finite G] [Finite K] [Finite F]
include P

theorem decreasing (i : Bool) {j k : ℕ} (a : j ≤ k) (b : k ≤ 6) :
    C.size_at i k ≤ C.size_at i j := by
  induction k, a using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    apply le_trans _ (ih (by omega))
    unfold Coroots.size_at
    rw [Coroots.weight,←mul_assoc]
    exact Nat.mul_le_mul_right _ (P.lower i (by omega : k < 6))

theorem ends (i : Bool) : C.size_at i 0 ≤ C.size_at i 6 := by
  have h := Nat.le_of_dvd (pow_pos (Nat.mul_pos Nat.card_pos Nat.card_pos) 3) P.divides
  unfold Coroots.size_at
  rw [P.positive i,Coroots.weight,mul_one,C.empty_tail,card_bot,one_mul,C.even_weight i 3]
  exact h

theorem exact_step (i : Bool) {j : ℕ} (a : j < 6) :
    Nat.card (C.tail i (j+1)) * Nat.card (C.root i j) = Nat.card (C.tail i j) := by
  have h : C.size_at i j ≤ C.size_at i (j+1) :=
    (P.decreasing i (Nat.zero_le _) a.le).trans
      ((P.ends i).trans (P.decreasing i (by omega) le_rfl))
  unfold Coroots.size_at at h
  rw [Coroots.weight,←mul_assoc] at h
  exact le_antisymm (P.lower i a) (Nat.le_of_mul_le_mul_right h (C.weight_pos i j))

theorem factor (i : Bool) {j : ℕ} (a : j < 6) {g : G} (h : g ∈ C.tail i j) :
    ∃ x ∈ C.tail i (j+1), ∃ y ∈ C.root i j, x*y = g := by
  have b := (Nat.bijective_iff_injective_and_card (C.combine i a)).mpr
    ⟨P.inject i a,by rw [Nat.card_prod,P.exact_step i a]⟩
  obtain ⟨⟨x,y⟩,e⟩ := b.surjective ⟨g,h⟩
  exact ⟨_,x.property,_,y.property,congrArg Subtype.val e⟩

end PositiveOrder

end QIso.Supplement.Hexagon
