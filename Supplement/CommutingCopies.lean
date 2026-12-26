import Supplement.CentralLift

/-!
# Testing a derived-group bound on a generating set

A commutator can drop a factor centralizing the other entry. In a
normal quotient it suffices to check pairs of generators.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Subgroup Separation
universe u
variable {G : Type u} [Group G]

theorem omit_right_factor (x y z : G) (h : Commute z y) : ⁅x*z,y⁆ = ⁅x,y⁆ := by
  rw [commutatorElement_def,commutatorElement_def,mul_assoc x z y,h.eq]
  group

theorem omit_left_factor (x y z : G) (h : Commute z x) : ⁅x,y*z⁆ = ⁅x,y⁆ := by
  rw [←commutatorElement_inv,omit_right_factor y x z h,commutatorElement_inv]

theorem commute_mod (D : Subgroup G) [D.Normal] (x y : G) :
    ⁅x,y⁆ ∈ D ↔
      let π := QuotientGroup.mk' D
      Commute (π x) (π y) := by
  dsimp only
  rw [commute_iff_eq,←commutatorElement_eq_one_iff_mul_comm,←map_commutatorElement,
    ←MonoidHom.mem_ker,QuotientGroup.ker_mk']

theorem commutator_from_generators {D : Subgroup G} [D.Normal] {s : Set G} (gen : Subgroup.closure s = ⊤)
    (pairs : ∀ x ∈ s, ∀ y ∈ s, ⁅x,y⁆ ∈ D) :
    _root_.commutator G ≤ D := by
  let π := QuotientGroup.mk' D
  apply commutator_le.mpr
  intro x hx y hy
  rw [←gen] at hx hy
  apply (commute_mod D x y).mpr
  change Commute (π x) (π y)
  induction hx,hy using Subgroup.closure_induction₂ with
  | mem x y hx hy => exact (commute_mod D x y).mp (pairs x hx y hy)
  | one_left => rw [map_one]; exact Commute.one_left _
  | one_right => rw [map_one]; exact Commute.one_right _
  | mul_left _ _ _ _ _ _ a b => rw [map_mul]; exact a.mul_left b
  | mul_right _ _ _ _ _ _ a b => rw [map_mul]; exact a.mul_right b
  | inv_left _ _ _ _ a => rw [map_inv]; exact a.inv_left
  | inv_right _ _ _ _ a => rw [map_inv]; exact a.inv_right

theorem perfect_derived {s : Set G} (gen : Subgroup.closure s = ⊤)
    (pairs : ∀ x ∈ s, ∀ y ∈ s, ⁅x,y⁆ ∈ ⁅_root_.commutator G,_root_.commutator G⁆) :
    Perfect (_root_.commutator G) :=
  le_antisymm (commutator_le_self _) (commutator_from_generators gen pairs)

theorem perfect_subgroup {H : Subgroup G} (h : Perfect H) : Perfect (⊤ : Subgroup H) := by
  apply Subgroup.map_injective H.subtype_injective
  rw [map_commutator,←MonoidHom.range_eq_map,H.range_subtype]
  exact h

theorem perfect_derived_subgroup (H : Subgroup G) (h : Perfect (_root_.commutator H)) :
    Perfect (⊤ : Subgroup (⁅H,H⁆ : Subgroup G)) := by
  apply perfect_subgroup
  have e := h.image H.subtype
  change Perfect ((⁅(⊤ : Subgroup H),⊤⁆ : Subgroup H).map H.subtype) at e
  rwa [map_commutator,←MonoidHom.range_eq_map,H.range_subtype] at e

end QIso.Supplement
