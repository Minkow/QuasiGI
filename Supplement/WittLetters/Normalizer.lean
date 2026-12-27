import Supplement.WittLetters.Permutation

/-!
# Automorphisms stabilizing a Sylow subgroup

The Sylow set has the same orbit for inner and for all
automorphisms. The stabilizer normalizes the corresponding
subgroup of inner automorphisms.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem sylow_stable (P : Sylow p G) :
    stabilizer (MulAut G) P ≤ (P.toSubgroup.map MulAut.conj).normalizer := by
  intro a e
  have b : a • P.toSubgroup = P.toSubgroup :=
    congrArg Sylow.toSubgroup (mem_stabilizer_iff.mp e)
  apply mem_normalizer_fintype
  rintro _ ⟨g,t,rfl⟩
  refine ⟨a g,by rw [←b]; exact aut_mem.mpr t,?_⟩
  apply MulEquiv.ext
  intro x
  simp only [MulAut.conj_apply,MulAut.mul_apply,map_mul,map_inv,MulAut.apply_inv_self]

theorem sylow_index (P : Sylow p G) :
    (stabilizer (MulAut G) P).index = P.toSubgroup.normalizer.index := by
  haveI : IsPretransitive (MulAut G) (Sylow p G) := by
    constructor
    intro Q R
    obtain ⟨g,h⟩ := exists_smul_eq G Q R
    exact ⟨MulAut.conj g,h⟩
  rw [index_stabilizer_of_transitive,P.card_eq_index_normalizer]

theorem sylow_bound (P : Sylow p G) {n : ℕ}
    (m : Nat.card (P.toSubgroup.map MulAut.conj).normalizer ∣
      n * Nat.card P.toSubgroup.normalizer) :
    Nat.card (MulAut G) ∣ n * Nat.card G := by
  have t := (stabilizer (MulAut G) P).card_mul_index
  rw [sylow_index] at t
  rw [←t,←P.toSubgroup.normalizer.card_mul_index,←mul_assoc]
  exact mul_dvd_mul ((card_dvd_of_le (sylow_stable P)).trans m) (dvd_refl _)

end QIso.Supplement.Witt
