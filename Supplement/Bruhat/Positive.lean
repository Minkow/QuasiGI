import Supplement.Bruhat.Closed
import Supplement.RootStrings.Separation

/-!
# Collecting products in the positive group

A closed set of m positive roots generates a p-group of order
at most q to the power m. Uniqueness of collected products is
not needed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

theorem sup_factors {H L : Subgroup G} (k : H ≤ L.normalizer) {g : G} (h : g ∈ H ⊔ L) :
    ∃ x ∈ H, ∃ y ∈ L, x*y = g := by
  change g ∈ (↑(H ⊔ L) : Set G) at h
  rw [coe_mul_of_left_le_normalizer_right _ _ k] at h
  exact Set.mem_mul.mp h

theorem sup_count [Finite G] {H L : Subgroup G} (k : H ≤ L.normalizer) :
    Nat.card (H ⊔ L : Subgroup G) ≤ Nat.card H * Nat.card L := by
  let f : H × L → (H ⊔ L : Subgroup G) := fun z =>
    ⟨z.1.val*z.2.val,mul_mem (mem_sup_left z.1.property) (mem_sup_right z.2.property)⟩
  rw [←Nat.card_prod]
  apply Nat.card_le_card_of_surjective f
  rintro ⟨g,h⟩
  obtain ⟨x,a,y,b,e⟩ := sup_factors k h
  exact ⟨(⟨x,a⟩,⟨y,b⟩),Subtype.ext e⟩

namespace LocalData
variable (D : LocalData P K G) [Fintype I]

abbrev U := D.block P.positiveRoots
abbrev rest (i : I) := D.block (P.positiveRoots.erase (simple i))

theorem positive (i : I) : (D.R i).pos ≤ D.U :=
  (D.pos i).ge.trans (D.in_block (P.mem_positiveRoots.mpr (P.simple_pos i)))

theorem rest_le (i : I) : D.rest i ≤ D.U := D.block_mono (Finset.erase_subset _ _)

theorem split (i : I) : D.U = (D.R i).pos ⊔ D.rest i := by
  have h := D.remove (P.mem_positiveRoots.mpr (P.simple_pos i))
  rw [D.pos] at h
  exact h

variable [Finite G]

theorem plus_normal (i : I) : (D.R i).pos ≤ (D.rest i).normalizer :=
  (D.pos i).ge.trans (D.normal_rest P.positives (P.mem_positiveRoots.mpr (P.simple_pos i)))

theorem collect (i : I) {g : G} (h : g ∈ D.U) :
    ∃ a : K, ∃ v ∈ D.rest i, (D.R i).X a * v = g := by
  rw [D.split i] at h
  obtain ⟨_,⟨a,rfl⟩,k⟩ := sup_factors (D.plus_normal i) h
  exact ⟨a,k⟩

variable [Finite K]

theorem count (p : ℕ) [CharP K p] {S : Finset (Vector I)} (h : P.Closed S) :
    IsPGroup p (D.block S) ∧ Nat.card (D.block S) ≤ Nat.card K ^ S.card := by
  by_cases z : S.Nonempty
  · obtain ⟨x,hx,t⟩ := Finset.exists_min_image S ht z
    have u := D.normal_rest h hx
    have b := D.size (h.pos x hx).1
    have l : (S.erase x).card < S.card := Finset.card_erase_lt_of_mem hx
    obtain ⟨q,c⟩ := count p (h.erase t)
    obtain ⟨_,_,e⟩ := Recognition.field_power (K := K) p
    rw [D.remove hx]
    refine ⟨(IsPGroup.of_card (b.trans e)).to_sup_of_normal_right' q u,?_⟩
    apply (sup_count u).trans
    rw [b,←Finset.card_erase_add_one hx,pow_succ']
    exact Nat.mul_le_mul_left _ c
  rw [Finset.not_nonempty_iff_eq_empty.mp z,D.block_empty]
  exact ⟨IsPGroup.of_card (n := 0) (by simp),by simp⟩
termination_by S.card

theorem primary (p : ℕ) [CharP K p] : IsPGroup p D.U := (D.count p P.positives).1

theorem upper_order : Nat.card D.U ≤ Nat.card K^P.positiveRoots.card :=
  (D.count (ringChar K) P.positives).2

end LocalData

end QIso.Supplement.SimplyLaced
