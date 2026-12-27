import Supplement.Panels.Positions

/-!
# Independent positive parameters

Every other positive root centralizes the chosen opposite element.
Only the identity in the remaining positive root does. This gives a
product lower bound without assuming unique factorization of U.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Panels
open Subgroup Equiv Hexagon
universe u v
variable {I : Type u} {K : I → Type v} [∀ i, Field (K i)] {G : Type v} [Group G]

namespace Frame
variable (P : Frame I K G)

def block (s : Finset I) : Subgroup G := ⨆ i ∈ s, P.pos i

theorem root_le {i : I} {s : Finset I} (m : i ∈ s) : P.pos i ≤ P.block s :=
  le_iSup₂_of_le i m le_rfl

theorem disjoint {i : I} {s : Finset I} (n : i ∉ s) : P.pos i ⊓ P.block s = ⊥ := by
  have t : P.block s ≤ centralizer {(P.axis i).Y 1} := by
    apply iSup₂_le
    intro j m
    rintro _ ⟨x,rfl⟩
    apply mem_centralizer_iff.mpr
    rintro _ rfl
    exact (P.cross j i (fun h => n (h ▸ m)) x 1).symm.eq
  apply eq_bot_iff.mpr
  rintro g ⟨⟨x,rfl⟩,m⟩
  have h : Commute ((P.axis i).X x) ((P.axis i).Y 1) :=
    (mem_centralizer_iff.mp (t m) _ (Set.mem_singleton _)).symm
  rw [(P.axis i).opposed_zero h,Axis.zero]
  exact one_mem _

variable [Finite G]

theorem size (s : Finset I) : ∏ i ∈ s, Nat.card (K i) ≤ Nat.card (P.block s) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact Nat.card_pos
  | @insert i s n ih =>
    have b : P.block s ≤ P.block (insert i s) :=
      iSup₂_le fun j t => P.root_le (Finset.mem_insert_of_mem t)
    have m := product_bound (P.disjoint n) (P.root_le (Finset.mem_insert_self i s)) b
    rw [Finset.prod_insert n,←(P.axis i).pos_card]
    exact (Nat.mul_le_mul_left _ ih).trans m

theorem order_in [Fintype I] {U : Subgroup G} (h : ∀ i, P.pos i ≤ U) :
    ∏ i : I, Nat.card (K i) ≤ Nat.card U :=
  (P.size Finset.univ).trans (card_le_of_le (show P.block Finset.univ ≤ U
    from iSup₂_le fun i _ => h i))

end Frame

end QIso.Supplement.Panels
