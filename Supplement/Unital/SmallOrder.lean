import Supplement.SplitFour.Solvability

/-!
# Solvability at order 216

The normalizer of a Sylow three-subgroup has index at most
four. The subgroup and the quotient of its normalizer by it
are both prime-power groups.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Unital
open Module Submodule Subgroup Isometry PolarPair SmallRank
open Polar hiding step
open Recognition Trim LowPolar Hyperbolic FullDegree
universe v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O} {T : Type v} [Group T]

theorem order_216 [Finite T] (d : Nat.card T = 216) : IsSolvable T := by
  let P : Sylow 3 T := Classical.arbitrary _
  let N := P.normalizer
  let Q := P.subgroupOf N
  have b : P.index ∣ 8 := by
    have k : P.index ∣ 3^3*8 := P.index_dvd_card.trans (dvd_of_eq d)
    exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
      P.not_dvd_index).symm.pow_right 3 |>.dvd_of_dvd_mul_left k
  have g : N.index ≤ 4 := by
    unfold N
    rw [←P.card_eq_index_normalizer]
    have a := P.card_dvd_index.trans b
    obtain ⟨l,h⟩ := (show Nat.card (Sylow 3 T) ∣ 8 from a)
    have t := card_sylow_modEq_one 3 T
    change Nat.card (Sylow 3 T) % 3 = 1 at t
    have v : 2 ≤ l := by
      by_contra! u
      have r := Nat.mul_le_mul_left (Nat.card (Sylow 3 T)) (by omega : l ≤ 1)
      have y := Nat.le_of_dvd (by decide : 0 < 8) a
      omega
    have := Nat.mul_le_mul_left (Nat.card (Sylow 3 T)) v
    omega
  haveI : IsSolvable Q := by
    letI := P.isPGroup'.isNilpotent
    exact solvable_of_solvable_injective
      (f := (subgroupOfEquivOfLe (H := P.toSubgroup) le_normalizer).toMonoidHom)
      (subgroupOfEquivOfLe le_normalizer).injective
  have v : Q.index ∣ 2^3 := by
    apply dvd_trans _ b
    exact ⟨N.index,(Subgroup.relIndex_mul_index le_normalizer).symm⟩
  have y : IsPGroup 2 (N ⧸ Q) := by
    obtain ⟨l,_,k⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp v
    exact IsPGroup.of_card (Q.index_eq_card.symm.trans k)
  letI := y.isNilpotent
  apply SplitFour.via_index N _ g
  apply solvable_of_ker_le_range Q.subtype (QuotientGroup.mk' Q)
  rw [Subgroup.range_subtype,QuotientGroup.ker_mk']

end QIso.Supplement.Unital
