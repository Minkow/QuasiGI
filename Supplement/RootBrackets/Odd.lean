import Supplement.RootBrackets.Cube

/-!
# Vanishing in odd characteristic

A torus element fixes C and E pointwise and acts by
negation on each intervening parameter. Uniqueness of
the two parameters does not use division by two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open Multiplicative

variable [Algebra F K] {L : Edge F K} {C : Coroots L G}
variable {P : Coordinates K F G} {i : Bool}
namespace Apartment
variable (S : Apartment P)
include S
variable [Finite G]
variable [Finite F] [Finite K]

theorem separate {a b : K} {x y : F} (h : P.D a * P.Z x = P.D b * P.Z y) :
    a = b ∧ x = y := by
  obtain ⟨_,C,i,R,o⟩ := S.placed
  have m : P.Z x * (P.Z y)⁻¹ = (P.D a)⁻¹ * P.D b := by
    rw [eq_inv_mul_iff_mul_eq,←mul_assoc,h,mul_inv_cancel_right]
  have r : P.Z x * (P.Z y)⁻¹ ∈ C.root i 2 := (C.root i 2).mul_mem
    (at_root o.third x) ((C.root i 2).inv_mem (at_root o.third y))
  have t : P.Z x * (P.Z y)⁻¹ ∈ C.tail i (2+1) := by
    rw [m]
    exact C.in_tail (by decide : 2+1 ≤ 3) (by decide) ((C.root i 3).mul_mem
      ((C.root i 3).inv_mem (at_root (o.d R) a)) (at_root (o.d R) b))
  have s := R.unique i 2 r t
  exact ⟨P.D_injective (inv_mul_eq_one.mp (m.symm.trans s)),P.Z_injective (mul_inv_eq_one.mp s)⟩

omit S [Finite G] [Finite F] [Finite K] in
theorem neg_fixed {E : Type v} [Field E] (n : (2 : E) ≠ 0) {a : E} (h : a = -a) : a = 0 := by
  have q : (2 : E)*a = 0 := by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr h
  exact (mul_eq_zero.mp q).resolve_left n

theorem ce_odd (n : ¬CharP F 2) (x : K) (y : F) : Commute (P.C x) (P.E y) := by
  obtain ⟨d,z,v⟩ := S.ce_coeff x y
  have r := congrArg (MulAut.conj (P.t (-1) (-1))) v
  rw [map_commutatorElement,P.C_weight,P.E_weight,map_mul,P.D_weight,P.Z_weight,S.sign,
    div_self',map_one,neg_sq,one_pow,div_one,div_one,Units.val_one,Units.val_one,one_mul,one_mul] at r
  have l : (P.lift (-1) : K) = -1 := by rw [S.included,Units.val_neg,Units.val_one,map_neg,map_one]
  rw [l,Units.val_neg,Units.val_one,neg_one_mul,neg_one_mul] at r
  obtain ⟨h,k⟩ := S.separate (v.symm.trans r)
  have p : (2 : F) ≠ 0 := fun e => n ((CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using e))
  have q : (2 : K) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap F K)).mpr p
  apply commutatorElement_eq_one_iff_commute.mp
  rw [v,neg_fixed q h,neg_fixed p k,P.init_D,P.init_Z,one_mul]

end Apartment

end QIso.Supplement.Hexagon
