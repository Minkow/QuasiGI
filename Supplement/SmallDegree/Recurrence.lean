import Supplement.SmallDegree.LevelChart

/-!
# Counting a level by one hyperbolic pair

The coordinate zero leaves a free scalar and the same level
in two fewer dimensions. All other coordinates contribute equally.
We count the origin in the singular level.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SmallDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}
open FullDegree Hyperbolic Index

variable [Finite K] [Finite V] (P : Pair O)
local notation "R" => P.part.rest

theorem recurrence (x : V) (w : R) (e : Same O w.val x) :
    Nat.card (Shell O x) =
      (Nat.card K-1) * (Nat.card K ^ (finrank K V - 2) * width O) +
      Nat.card K * Nat.card (Shell P.residual w) := by
  letI := Fintype.ofFinite K
  rw [←Nat.card_congr (Equiv.sigmaFiberEquiv (coordinate P x)),Nat.card_sigma,
    ←Finset.sum_erase_add _ _ (Finset.mem_univ (0 : K)),slice_zero P x w e]
  have t := Finset.sum_congr (s₁ := Finset.univ.erase (0 : K)) rfl
    (fun c hc => slice_nz P x (Finset.mem_erase.mp hc).1)
  rw [t,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,←Nat.card_eq_fintype_card,smul_eq_mul]

theorem singular_count :
    Nat.card (Shell O 0) =
      (Nat.card K-1) * (Nat.card K ^ (finrank K V - 2) * width O) +
      Nat.card K * Nat.card (Shell P.residual 0) :=
  recurrence P 0 0 ⟨rfl,rfl⟩

theorem residual_level (hi : Wide O) (x : V) :
    ∃ z : R, Same O z.val x := by
  obtain ⟨z,h⟩ := add_residue P hi 0 x (fun _ => O.B.zero_right _)
  rw [add_zero] at h
  exact ⟨z,h⟩

theorem level_floor (hi : Wide O) (x : V) :
    (Nat.card K-1) * (Nat.card K ^ (finrank K V - 2) * width O) + Nat.card K ≤
      Nat.card (Shell O x) := by
  obtain ⟨P⟩ := PolarIndex.pair O hi.dim
  obtain ⟨z,h⟩ := residual_level P hi x
  rw [recurrence P x z h]
  letI : Nonempty (Shell P.residual z) := ⟨⟨z,rfl,rfl⟩⟩
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ Nat.card_pos) _

end QIso.Supplement.SmallDegree
