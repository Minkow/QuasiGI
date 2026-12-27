import Supplement.WittAction.Normalizers

/-!
# A subgroup containing the primes seven and twenty-three

Transfer at the long cycle forces the full normalizer, and
hence the prime eleven. Transitivity controls the factor
lost at the second normalizer.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

theorem full_or_small {l p n : ℕ} (d : 0 < l) (h : p.Prime)
    (t : l ∣ n) (k : n ∣ l*p) : n = l*p ∨ n = l := by
  obtain ⟨m,rfl⟩ := t
  rcases h.eq_one_or_self_of_dvd _ ((Nat.mul_dvd_mul_iff_left d).mp k) with rfl|rfl
  · right; rw [mul_one]
  exact Or.inl rfl

namespace Action
variable (D : Action G X)
include D
variable [Finite G] [Finite X] [FaithfulSMul G X]
variable {K : Subgroup G}
variable (a : 7 ∣ Nat.card K) (b : 23 ∣ Nat.card K)
include a b

theorem inside_large (Q : Sylow 23 K) : Nat.card Q.toSubgroup.normalizer = 253 := by
  let P : Sylow 7 K := Classical.choice inferInstance
  have t : ¬ 23^2 ∣ Nat.card G := fun k =>
    (by decide : ¬23^2 ∣ 244823040) (k.trans D.divides)
  have c := once Q b (fun k => t (k.trans K.card_subgroup_dvd_card))
  have f := noncentral Q P c (D.prime_to_large P a)
  obtain ⟨R,r⟩ := in_larger Q c t
  have w := normalizer_mono Q.toSubgroup
  rw [←r,D.norm_large] at w
  have m := card_dvd_of_le Q.toSubgroup.le_normalizer
  rw [c] at m
  refine (full_or_small (by decide) (by decide : Nat.Prime 11) m w).resolve_right (fun h => f ?_)
  have e := Subgroup.eq_of_le_of_card_ge Q.toSubgroup.le_normalizer (by rw [c,h])
  letI := isCyclic_of_prime_card c
  letI := IsCyclic.commGroup (α := Q.toSubgroup)
  exact e.ge.trans Q.toSubgroup.le_centralizer

theorem has_large : 253 ∣ Nat.card K := by
  let Q : Sylow 23 K := Classical.choice inferInstance
  exact (dvd_of_eq (D.inside_large a b Q).symm).trans Q.toSubgroup.normalizer.card_subgroup_dvd_card

theorem large_residue : K.index ≡ 1 [MOD 23] := by
  let P : Sylow 23 G := Classical.choice inferInstance
  let Q : Sylow 23 K := Classical.choice inferInstance
  exact index_ratio K P Q (by rw [D.norm_large,D.inside_large a b,one_mul])

theorem eleven_residue [IsPretransitive K X] :
    K.index ≡ 1 [MOD 11] ∨ K.index ≡ 5 [MOD 11] := by
  let P : Sylow 11 G := Classical.choice inferInstance
  let Q : Sylow 11 K := Classical.choice inferInstance
  have t : ¬ 11^2 ∣ Nat.card G := fun k =>
    (by decide : ¬11^2 ∣ 244823040) (k.trans D.divides)
  have c := once Q ((by decide : 11 ∣ 253).trans (D.has_large a b))
    (fun k => t (k.trans K.card_subgroup_dvd_card))
  obtain ⟨R,r⟩ := in_larger Q c t
  have w := normalizer_mono Q.toSubgroup
  rw [←r,D.norm_eleven] at w
  have l := D.size
  rcases full_or_small (by omega) (by decide : Nat.Prime 5) (D.fixed_factor Q c) w with h|h
  · exact Or.inl (index_ratio K P Q (by rw [D.norm_eleven,h,one_mul]))
  exact Or.inr (index_ratio K P Q (by rw [D.norm_eleven,h,mul_comm 5]))

end Action

end QIso.Supplement.Witt
