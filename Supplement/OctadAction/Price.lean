import Supplement.OctadAction.Index

/-!
# The kernel and the order of a tuple stabilizer

The action has three more points than the length of a tuple.
The index of the permutation image is therefore at most six.
At degree seven or above it divides two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {K : Type v} [Group K] [Finite K] {Y : Type u} [Finite Y] [MulAction K Y]
  {s : ℕ} {U : Set Y}

theorem balance (d : IsMultiplyPretransitive K Y s)
    (y : Nat.card Y = s+3) (u : U.ncard = s) :
    (toPermHom K Y).range.index * Nat.card (fixingSubgroup K U) =
      6 * Nat.card (toPermHom K Y).ker := by
  let f := toPermHom K Y
  have t := d.index_of_fixingSubgroup_mul u
  rw [show Nat.card Y - s = 3 by omega,show Nat.factorial 3 = 6 by decide] at t
  apply Nat.eq_of_mul_eq_mul_left (show 0 < (fixingSubgroup K U).index from
    Nat.pos_of_ne_zero index_ne_zero_of_finite)
  change _ * (f.range.index * _) = _ * (6 * Nat.card f.ker)
  rw [mul_left_comm,Subgroup.index_mul_card,←mul_assoc,t,
    ←Nat.card_perm,←f.range.index_mul_card,mul_assoc,
    ←index_ker,Subgroup.index_mul_card]

theorem price (d : IsMultiplyPretransitive K Y s)
    (y : Nat.card Y = s+3) (u : U.ncard = s)
    (k : Nat.card (toPermHom K Y).ker ∣ 16) :
    ∃ m : ℕ, m * Nat.card (fixingSubgroup K U) = 96 ∧
      m ∣ 96 ∧ (7 ≤ Nat.card Y → m ∣ 32) := by
  let f := toPermHom K Y
  have h : f.ker ≤ fixingSubgroup K U := by
    intro g e
    exact (mem_fixingSubgroup_iff K).mpr fun z _ => Equiv.congr_fun (MonoidHom.mem_ker.mp e) z
  have v := balance d y u
  have q : f.range.index ∣ 6 := by
    apply Nat.dvd_of_mul_dvd_mul_right (show 0 < Nat.card f.ker from Nat.card_pos)
    rw [←v]
    exact mul_dvd_mul (dvd_refl _) (card_dvd_of_le h)
  obtain ⟨t,e⟩ := k
  have b : t ∣ 16 := dvd_of_mul_left_eq _ e.symm
  refine ⟨f.range.index*t,?_,mul_dvd_mul q b,fun a =>
    mul_dvd_mul (narrow _ a (Nat.le_of_dvd (by decide) q)) b⟩
  rw [mul_right_comm,v,mul_assoc,←e]
  rfl

end QIso.Supplement.Witt
