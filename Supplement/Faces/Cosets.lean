import Supplement.Outer.Derived
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The second derived group fixes all cosets of an index-three subgroup

The quotient is used only as a set. The even permutations of a
set of size at most three commute.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Faces
universe u

open Subgroup Equiv Perm

theorem cyclic {G : Type u} [Group G] [Finite G] (d : Nat.card G ≤ 3) :
    IsCyclic G := by
  have p : 0 < Nat.card G := Nat.card_pos
  by_cases h : Nat.card G = 3
  · exact isCyclic_of_prime_card h
  apply isCyclic_of_card_dvd_prime (p := 2)
  rcases show Nat.card G = 1 ∨ Nat.card G = 2 by omega with k|k <;> simp [k]

theorem three {I : Type u} [Finite I] (s : Nat.card I ≤ 3) :
    derivedSeries (Perm I) 2 = ⊥ := by
  letI := Fintype.ofFinite I
  rcases subsingleton_or_nontrivial I with a|a
  · apply bot_unique
    exact fun _ _ => Subgroup.mem_bot.mpr (Subsingleton.elim _ _)
  haveI := cyclic (G := alternatingGroup I) (by
    rw [nat_card_alternatingGroup]
    exact (Nat.div_le_div_right (Nat.factorial_le s)).trans (by decide))
  have l : derivedSeries (Perm I) 1 ≤ alternatingGroup I := by
    apply commutator_le.mpr
    intro x _ y _
    rw [mem_alternatingGroup,map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)]
  apply bot_unique
  apply commutator_le.mpr
  intro x u y v
  apply Subgroup.mem_bot.mpr
  exact commutatorElement_eq_one_iff_mul_comm.mpr
    (congrArg Subtype.val (IsCyclic.commutative.comm (⟨x,l u⟩ : alternatingGroup I) ⟨y,l v⟩))

theorem second {G : Type u} [Group G] [Finite G] (H : Subgroup G) (h : H.index ≤ 3) :
    derivedSeries G 2 ≤ H := by
  let ρ := MulAction.toPermHom G (G ⧸ H)
  have l := map_derivedSeries_le_derivedSeries ρ 2
  rw [three (by rwa [←H.index_eq_card])] at l
  intro g m
  have k : ρ g = 1 := Subgroup.mem_bot.mp (l (Subgroup.mem_map_of_mem ρ m))
  have t : ((g*1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) :=
    Equiv.congr_fun k ((1 : G) : G ⧸ H)
  simpa only [inv_one,one_mul,mul_one] using QuotientGroup.eq.mp t.symm

end QIso.Supplement.Faces
