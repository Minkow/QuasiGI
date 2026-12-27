import Supplement.BinaryFour.Swaps
import Supplement.Index.Isometries

/-!
# The six-letter representation exhausts the full isometry group

The triangular upper bound gives at most 1024 isometries.
A subgroup surjecting onto the symmetric group on six letters
therefore has index one and trivial kernel.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.BinaryFour
open Module Submodule Polar Isometry FullDegree Recognition
open Equiv
universe v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {D : Model K V} {x y z : V}

open Subgroup
variable [Finite K] [Finite V]

theorem upper (O : Model K V) (d : finrank K V = 4) (q : Nat.card K = 2) :
    Nat.card (fullGroup O) ≤ 1024 := by
  letI := Implementer.finiteLinear K V
  have b := Index.form_order O.B
  rw [d,q] at b
  have t := Subgroup.card_le_of_le (show fullGroup O ≤ O.B.iso from inf_le_left)
  apply t.trans
  by_contra! h
  have k := Nat.pow_le_pow_left (show 1025 ≤ Nat.card O.B.iso from h) 2
  exact (by decide : ¬1025^2 ≤ 2^(4*(4+1))) (k.trans b)

theorem symmetric (O : Model K V) (d : finrank K V = 4) (q : Nat.card K = 2)
    (s : LowPolar.SplitCase O) :
    Nonempty (fullGroup O ≃* Perm (Fin 6)) := by
  have flat : Flat O := by
    rcases s with ⟨c,h⟩|h
    · by_cases z : c = 0
      · exact (h (by rw [z,map_zero])).elim
      exact (h (by rw [binary_one q z,map_one])).elim
    exact fun x => O.vanishes (h x)
  letI := Implementer.finiteLinear K V
  obtain ⟨P⟩ := LowPolar.split_pair s (by omega)
  obtain ⟨R⟩ := LowPolar.split_pair (O := P.residual) (s.imp id fun f x => f x.val)
    (by have := P.rank; omega)
  letI := Fintype.ofFinite (Letters K)
  have c : Fintype.card (Letters K) = 6 := by rw [←Nat.card_eq_fintype_card,card q]
  have m : Nat.card (Perm (Letters K)) = 720 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,c]
    decide
  have j := onto P R q flat
  have k := Subgroup.card_dvd_of_surjective (act P R) j
  have z := (group P R).card_subgroup_dvd_card
  have r := upper O d q
  have e := Nat.eq_of_dvd_of_lt_two_mul Nat.card_pos.ne' (k.trans z) (by omega)
  have w : Nat.card (group P R) = Nat.card (fullGroup O) :=
    le_antisymm (group P R).card_le_card_group (e ▸ Nat.le_of_dvd Nat.card_pos k)
  have a : fullGroup O ≃* group P R :=
    Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr ((group P R).eq_top_of_card_eq w).symm)
  letI := Fintype.ofFinite (group P R)
  have b : Function.Bijective (act P R) := by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    exact ⟨j,by rw [←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,w,e]⟩
  exact ⟨(a.trans (MulEquiv.ofBijective _ b)).trans (Fintype.equivFinOfCardEq c).permCongrHom⟩

end QIso.Supplement.BinaryFour
