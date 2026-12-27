import Supplement.WittLetters.Normalizer
import Quasigroup.OuterAction

/-!
# The outer quotient for a recognized action

In degrees at most twenty-four a subgroup of order 23 has
permutation normalizer of order dividing 506. Apply this to
the image in the inner group, without assuming it is Sylow
in the automorphism group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

theorem normalizer23 [Finite G] {Y : Type w} [Finite Y] (ρ : G →* Perm Y)
    (i : Function.Injective ρ) (s : Nat.card Y ≤ 24)
    {H : Subgroup G} (c : Nat.card H = 23) : Nat.card H.normalizer ∣ 506 := by
  letI := MulAction.compHom Y ρ
  haveI : FaithfulSMul G Y := ⟨fun {_ _} h => i (Equiv.ext h)⟩
  obtain ⟨k,l,r,m⟩ := divisor Y c
  rw [show k = 1 by omega] at m
  have a : (Nat.card (Fix H Y)).factorial = 1 :=
    Nat.factorial_eq_one.mpr (by omega)
  rw [a] at m
  exact m

namespace Recognized
variable (R : Recognized G X) [Finite G] [Finite X] [FaithfulSMul G X]
include R

theorem aut (s : Nat.card X ≤ 24) (P : Sylow 23 G)
    (p : Nat.card P = 23) (m : Nat.card P.toSubgroup.normalizer = 253) :
    Nat.card (MulAut G) ∣ 2 * Nat.card G := by
  apply sylow_bound P
  rw [m]
  exact normalizer23 R.letters R.injective s ((card_map_of_injective R.conj_injective).trans p)

omit [Finite X] in
theorem outer_card {n : ℕ} (h : Nat.card (MulAut G) ∣ n * Nat.card G) :
    Nat.card (Factors.Out G) ∣ n := by
  have c : Nat.card (Factors.inners G) = Nat.card G :=
    (Nat.card_congr (MonoidHom.ofInjective R.conj_injective).toEquiv).symm
  rw [←(Factors.inners G).index_mul_card,c,Subgroup.index_eq_card] at h
  exact Nat.dvd_of_mul_dvd_mul_right Nat.card_pos h

omit [Finite X] in
theorem soluble (h : Nat.card (MulAut G) ∣ 2 * Nat.card G) :
    IsSolvable (Factors.Out G) := by
  haveI := isCyclic_of_card_dvd_prime (R.outer_card h)
  exact isSolvable_of_comm fun _ _ => IsCyclic.commutative.comm _ _

end Recognized

end QIso.Supplement.Witt
