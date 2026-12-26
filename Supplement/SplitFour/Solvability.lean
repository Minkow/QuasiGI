import Supplement.RankOne.Small

/-!
# Solvability from a subgroup of index at most four

The quotient set need not carry a group law. The kernel of
its permutation action is contained in the given subgroup.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SplitFour
open Module Submodule Subgroup Isometry PolarPair SmallRank
open _root_.Matrix (SpecialLinearGroup)
open Polar hiding step
open Recognition Trim LowPolar
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {H : Subgroup (V ≃ₗ[K] V)}
  {x y z : V} {g : V ≃ₗ[K] V} {T : Type v} [Group T]

theorem via_index [Finite T] (A : Subgroup T) (s : IsSolvable A) (k : A.index ≤ 4) :
    IsSolvable T := by
  rw [A.index_eq_card] at k
  letI := RankOne.perm k
  let f := MulAction.toPermHom T (T ⧸ A)
  apply solvable_of_ker_le_range A.subtype f
  rw [Subgroup.range_subtype]
  intro g h
  have e := Equiv.congr_fun (MonoidHom.mem_ker.mp h) (QuotientGroup.mk (1 : T))
  have d : (QuotientGroup.mk (g*1) : T ⧸ A) = QuotientGroup.mk 1 := e
  simpa only [mul_one,inv_one,one_mul] using QuotientGroup.eq.mp d.symm

theorem inside {G : Type v} [Group G] (H L : Subgroup G) [Finite G] (h : H ≤ L)
    (s : IsSolvable H) (b : Nat.card L ≤ 4 * Nat.card H) : IsSolvable L := by
  let f := Subgroup.inclusion h
  have t : IsSolvable f.range :=
    solvable_of_surjective (f := f.rangeRestrict) f.rangeRestrict_surjective
  apply via_index f.range t
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos : 0 < Nat.card f.range)
  rw [Subgroup.index_mul_card, Nat.card_congr (Equiv.ofBijective f.rangeRestrict
    ⟨fun _ _ e => Subgroup.inclusion_injective h (congrArg Subtype.val e),
      f.rangeRestrict_surjective⟩).symm]
  exact b

theorem special [Finite K] (q : Nat.card K ≤ 3) :
    IsSolvable (SpecialLinearGroup (Fin 2) K) := by
  letI := RankOne.two_space (K := K) (V := Fin 2 → K) (by rw [finrank_pi,Fintype.card_fin]) q
  exact solvable_of_solvable_injective SpecialLinearGroup.toLin'_injective

end QIso.Supplement.SplitFour
