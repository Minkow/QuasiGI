import Supplement.EightRoots.Sylow

/-!
# Bounding the order from the cover

A Tits automorphism moving a field element moves it again
under its square. Thus a field of characteristic two supporting
the nontrivial chart has at least eight elements. Counting both
orientations with multiplicity now suffices.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F} {P : Link S G}

theorem field_size [Finite F] (T : Suzuki.Twist F) : 8 ≤ Nat.card F := by
  obtain ⟨a,h⟩ := Suzuki.moves T
  have z : a ≠ 0 := by rintro rfl; exact h (map_zero _)
  have o : a ≠ 1 := by rintro rfl; exact h (map_one _)
  have s : T.σ (T.σ a) ≠ a := by
    rw [T.twice,sq]
    exact fun e => o (mul_left_cancel₀ z (e.trans (mul_one _).symm))
  have b : T.σ (T.σ a) ≠ T.σ a := fun e => h (T.σ.injective e)
  have n : T.σ a ≠ 0 := (map_ne_zero_iff T.σ T.σ.injective).mpr z
  have m : T.σ a ≠ 1 := fun e => o (T.σ.injective (e.trans (map_one _).symm))
  have y : T.σ (T.σ a) ≠ 0 := (map_ne_zero_iff T.σ T.σ.injective).mpr n
  have c : T.σ (T.σ a) ≠ 1 := fun e => m (T.σ.injective (e.trans (map_one _).symm))
  letI := Fintype.ofFinite F
  have t : 5 ≤ Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    have u := Finset.card_le_univ ({T.σ (T.σ a),T.σ a,a,0,1} : Finset F)
    rwa [Finset.card_insert_of_notMem (by simp [b,s,y,c]),
      Finset.card_insert_of_notMem (by simp [h,n,m]),
      Finset.card_insert_of_notMem (by simp [z,o]),
      Finset.card_insert_of_notMem (by simp),Finset.card_singleton] at u
  obtain ⟨k,_,e⟩ := Recognition.field_power (K := F) 2
  rw [e] at t ⊢
  have d : 3 ≤ k := by
    by_contra! l
    have j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ 2)
    omega
  exact Nat.pow_le_pow_right (by decide : 0 < 2) d

namespace Link
variable (P) [Finite F] [Finite G]

theorem word_normal (i : Bool) (j : ℕ) : P.word i j ∈ P.t.range.normalizer := by
  induction j generalizing i with
  | zero => exact one_mem _
  | succ j ih => exact mul_mem (P.turn_normal i) (ih (!i))

theorem shifted_torus (i : Bool) (j : ℕ) {t : G} (h : t ∈ P.t.range) :
    (P.word i j)⁻¹ * t * P.word i j ∈ P.t.range := by
  rwa [←move_mem,move_iff.mpr (P.word_normal i j)]

theorem orbit (t : G) (h : t ∈ P.t.range) : MulAut.conj t ∈ P.both := by
  apply (Opposition.mem_pair _ _).mpr
  refine ⟨move_iff.mpr (P.torus_normal h),?_⟩
  have m := P.shifted_torus true 8 h
  rw [P.longest] at m
  have e := move_iff.mpr (P.torus_normal m)
  change move t (move P.long P.U) = _
  rw [←move_mul]
  have d := congrArg (move P.long) e
  rwa [←move_mul,←mul_assoc,←mul_assoc,mul_inv_cancel,one_mul] at d

end Link

namespace Link.Intervals
variable (D : P.Intervals) [Finite F] [Finite G]
include D

theorem torus_index : P.t.range.index ≤ Nat.card F ^ 26 := by
  let f (p : (Bool × Fin 9) × P.U × P.borel) : G :=
    p.2.1.val * P.word p.1.1 p.1.2.val * p.2.2.val
  have v : Function.Surjective f := by
    intro x
    obtain ⟨i,j,h,a,u,b,t,d⟩ := D.cover x
    obtain ⟨r,l,y,c,rfl⟩ := P.right_parts u
    have k := P.borel.mul_mem (P.T_le (P.shifted_torus i j c)) t
    refine ⟨((i,⟨j,by omega⟩),⟨r,l⟩,⟨_,k⟩),?_⟩
    change r * P.word i j * ((P.word i j)⁻¹*y*P.word i j*b) = x
    rw [←d]
    simp only [←mul_assoc,mul_inv_cancel_right]
  have m := Nat.card_le_card_of_surjective _ v
  rw [Nat.card_prod,Nat.card_prod,Nat.card_prod,Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool,Nat.card_fin,D.borel_size,D.cardinal,←P.t.range.index_mul_card,
    ←mul_assoc,←mul_assoc] at m
  have a : 2*9 ≤ Nat.card F ^ 2 :=
    le_trans (by decide : 2*9 ≤ 8^2) (Nat.pow_le_pow_left (field_size S) _)
  apply (Nat.le_of_mul_le_mul_right m Nat.card_pos).trans
  exact ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a))).trans_eq
    (by rw [←pow_add,←pow_add])

theorem order : Nat.card G ≤ Nat.card F ^ 28 := by
  rw [←P.t.range.index_mul_card]
  have z : Nat.card P.t.range ≤ Nat.card F ^ 2 :=
    (Nat.le_of_dvd (pow_pos Nat.card_pos _) P.torus_dvd).trans
      (Nat.pow_le_pow_left (by rw [Nat.card_units]; omega) _)
  exact (Nat.mul_le_mul D.torus_index z).trans_eq (by rw [←pow_add])

end Link.Intervals

end QIso.Supplement.Octagon
