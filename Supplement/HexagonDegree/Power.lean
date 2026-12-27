import Supplement.HexagonDegree.Trace
import Supplement.HexagonDegree.Double
import Supplement.HexagonDegree.Orders

/-!
# Permutation degrees and automorphism orders

Store a power d^(e+1) only when d already exceeds 2^e.
For split root fields of characteristic three the two pairs
give the extra factor needed at order nine.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open Equiv Multiplicative
universe w

variable [Algebra F K]

def RootData (K F G : Type v) [Field K] [Field F] [Algebra F K] [Group G] : Prop :=
  ((Nat.card K = Nat.card F ∨ Nat.card K = Nat.card F^3) ∧ Nonempty (TraceRoots K F G)) ∨
    (Nat.card K = Nat.card F ∧ CharP F 3 ∧ Nonempty (DoubleRoots F G))

namespace Gallery

variable {L : Edge F K} {C : Coroots L G} [Finite G] [Finite F] [Finite K] (D : Gallery C)
  {X : Type w} [Finite X] (ρ : G →* Perm X)

include D in
theorem regular (size : 2 < Nat.card K) (e : Nat.card K = Nat.card F ∨ Nat.card K = Nat.card F^3)
    (R : TraceRoots K F G) (s : 2^26 < Nat.card (MulAut G)) (i : Function.Injective ρ) :
    2^5 ≤ Nat.card X ∧ Nat.card (MulAut G) ≤ Nat.card X^6 := by
  have h := R.degree ρ i
  rcases e with e|e
  · have u := D.split_large size e s
    rw [e,←pow_succ'] at h
    refine ⟨le_trans (by decide : 2^5 ≤ 4^3) ((Nat.pow_le_pow_left u 3).trans h),?_⟩
    apply (D.split_order size e).trans
    apply le_trans _ (Nat.pow_le_pow_left h 6)
    rw [←pow_mul]
    exact Nat.pow_le_pow_right Nat.card_pos (by decide)
  have u : 2 ≤ Nat.card F := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  rw [e,←pow_add] at h
  refine ⟨(Nat.pow_le_pow_left u 5).trans h,?_⟩
  apply (D.cubic_order size e).trans
  apply le_trans _ (Nat.pow_le_pow_left h 6)
  rw [←pow_mul]

include D in
theorem bad_prime (size : 2 < Nat.card K) (e : Nat.card K = Nat.card F) [CharP F 3]
    (R : DoubleRoots F G) (s : 2^26 < Nat.card (MulAut G)) (i : Function.Injective ρ) :
    2^7 ≤ Nat.card X ∧ Nat.card (MulAut G) ≤ Nat.card X^8 := by
  have u := D.split_large size e s
  obtain ⟨n,m,r⟩ := Recognition.field_power (K := F) 3
  have l : 2 ≤ n := by
    by_contra! z
    rw [show n = 1 by omega,pow_one] at r
    omega
  have t : 9 ≤ Nat.card F := (Nat.pow_le_pow_right (by decide : 0 < 3) l).trans_eq r.symm
  have h := R.degree (by omega) ρ i
  rw [←mul_assoc] at h
  have y := (Nat.mul_le_mul (by omega : 16 ≤ 2 * (Nat.card F-1)) t).trans h
  have v : Nat.card F ^ 2 ≤ Nat.card X := by
    rw [sq]
    exact (Nat.mul_le_mul_right _ (by omega : Nat.card F ≤ 2 * (Nat.card F-1))).trans h
  refine ⟨by omega,(D.split_order size e).trans ?_⟩
  rw [show 16=2*8 from rfl,pow_mul]
  exact Nat.pow_le_pow_left v 8

include D in
theorem powers (size : 2 < Nat.card K) (a : RootData K F G)
    (s : 2^26 < Nat.card (MulAut G)) (i : Function.Injective ρ) :
    ∃ m : ℕ, 5 ≤ m ∧ 2^m ≤ Nat.card X ∧ Nat.card (MulAut G) ≤ Nat.card X^(m+1) := by
  rcases a with ⟨e,⟨R⟩⟩|⟨e,_,⟨R⟩⟩
  · exact ⟨5,le_rfl,D.regular ρ size e R s i⟩
  exact ⟨7,by decide,D.bad_prime ρ size e R s i⟩

end Gallery

end QIso.Supplement.Hexagon
