import Supplement.SmallRank.Product

/-!
# An order comparison with room for three generators

The joint diagonal and nonsplit orders give a common bound on two
hyperbolic pairs. A split chart in dimension six instead uses the
minimum permutation degree of the special linear group on three
coordinates.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LowPolar
open Module Submodule Polar Isometry
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V]
open Subgroup Overlap
variable {O : Model K V} {n : ℕ}
  {T : Type v} [Group T]

variable [Finite T] [IsSimpleGroup T]

omit [Finite T] [IsSimpleGroup T] in
theorem triangular (e : T ≃* Projectivization (fullGroup O)) {d : ℕ}
    (h : finrank K V * (finrank K V + 1) ≤ d * 2) : Nat.card T ≤ Nat.card K ^ d := by
  apply le_of_not_gt
  intro z
  have r := Nat.pow_lt_pow_left z (by decide : 2 ≠ 0)
  rw [←pow_mul] at r
  exact r.not_ge ((PolarIndex.order e).trans (Nat.pow_le_pow_right Nat.card_pos h))

omit [Finite T] [IsSimpleGroup T] in
theorem tiny_field (m : finrank K V ≤ 6) (e : T ≃* Projectivization (fullGroup O))
    (s : Nat.card K ≤ 4) : Nat.card T ≤ 2^42 := by
  have b := triangular (d := 21) e ((Nat.mul_le_mul m (Nat.succ_le_succ m)).trans (by decide))
  exact b.trans ((Nat.pow_le_pow_left s _).trans (by decide))

omit [Finite T] in
theorem absorb (t : T) : (32*Threshold.height t)^34 ≤ Threshold.height t ^ 40 := by
  have l : 2^40 ≤ Threshold.height t := le_max_left _ _
  rw [mul_pow,show 40 = 6+34 from rfl,pow_add]
  exact Nat.mul_le_mul_right _ ((by decide : 32^34 ≤ (2^40)^6).trans (Nat.pow_le_pow_left l _))

theorem basic_order (A : Chart O 2) (large : 4 < Nat.card K)
    (e : T ≃* Projectivization (fullGroup O)) :
    ∃ t : T, Nat.card K * (Nat.card (fixedUnits O.s)+1) ≤ 32 * Threshold.height t := by
  obtain ⟨t,k⟩ := SmallRank.joint_order A large e
  have h : orderOf t ≤ Threshold.height t := le_trans (le_max_right _ _) (le_max_right _ _)
  have j : Nat.card (fixedUnits O.s)+1 ≤ 2 * Nat.card (fixedUnits O.s) := by
    have p : 0 < Nat.card (fixedUnits O.s) := Nat.card_pos
    omega
  refine ⟨t,(Nat.mul_le_mul (show Nat.card K ≤ Nat.card K + 1 by omega) j).trans ?_⟩
  rw [mul_left_comm]
  omega

theorem two_chart (A : Chart O 2) (e : T ≃* Projectivization (fullGroup O))
    {k : ℕ} (h : finrank K V * (finrank K V + 1) * k ≤ 102) :
    ∃ t : T, Nat.card T ^ k ≤ Threshold.height t ^ 40 := by
  have z : Nat.card T ^ k ≤ Nat.card K ^ 51 := by
    have u := Nat.pow_le_pow_left (PolarIndex.order e) k
    rw [←pow_mul,←pow_mul,mul_comm 2 k] at u
    by_contra! l
    have r := Nat.pow_lt_pow_left l (by decide : 2 ≠ 0)
    rw [←pow_mul,←pow_mul] at r
    exact r.not_ge (u.trans (Nat.pow_le_pow_right Nat.card_pos h))
  rcases le_or_gt (Nat.card K) 4 with s|s
  · have b : 2^40 ≤ Threshold.height (1 : T) := le_max_left _ _
    exact ⟨1,z.trans ((Nat.pow_le_pow_left s _).trans ((by decide : 4^51 ≤ (2^40)^40).trans
      (Nat.pow_le_pow_left b _)))⟩
  obtain ⟨t,l⟩ := basic_order A s e
  have r : Nat.card K ^ 3 ≤ (32 * Threshold.height t)^2 := by
    rw [show (3 : ℕ) = 2+1 from rfl,pow_succ]
    apply le_trans (Nat.mul_le_mul_left _ (field_square O.s))
    rw [←mul_pow]
    exact Nat.pow_le_pow_left l _
  refine ⟨t,z.trans (le_trans ?_ (absorb _))⟩
  rw [show (51 : ℕ) = 3*17 from rfl,pow_mul,show (34 : ℕ) = 2*17 from rfl,pow_mul]
  exact Nat.pow_le_pow_left r _

theorem size_six (h : finrank K V = 6) (e : T ≃* Projectivization (fullGroup O)) :
    ∃ t : T, Nat.card T ^ 3 ≤ Threshold.height t ^ 40 := by
  rcases le_or_gt (Nat.card K) 4 with s|s
  · have b : 2^40 ≤ Threshold.height (1 : T) := le_max_left _ _
    exact ⟨1,(Nat.pow_le_pow_left (tiny_field h.le e s) _).trans
      ((by decide : (2^42)^3 ≤ (2^40)^40).trans (Nat.pow_le_pow_left b _))⟩
  have d : ∃ t : T, Nat.card K ^ 2 ≤ 32 * Threshold.height t := by
    by_cases u : SplitCase O
    · obtain ⟨A⟩ := full_chart u 3 (by omega)
      have l : Nat.card K ^ 2 ≤ Threshold.height (1 : T) :=
        (index A (by omega) (by decide) e).trans ((le_max_left _ _).trans (le_max_right _ _))
      exact ⟨1,by omega⟩
    unfold SplitCase Hyperbolic.Twisted at u
    push_neg at u
    obtain ⟨A⟩ := PolarIndex.chart O 2 (by omega)
    obtain ⟨t,l⟩ := basic_order A s e
    exact ⟨t,by rw [sq]; exact (Nat.mul_le_mul_left _ (field_size _ u.1)).trans l⟩
  obtain ⟨t,l⟩ := d
  have w := Nat.pow_le_pow_left (triangular (d := 21) e (by rw [h])) 3
  refine ⟨t,w.trans (le_trans ?_ ((Nat.pow_le_pow_left l 34).trans (absorb _)))⟩
  rw [←pow_mul,←pow_mul]
  exact Nat.pow_le_pow_right Nat.card_pos (by decide)

theorem near_square {k : ℕ} (p : 2 ≤ k)
    (s : ∃ t : T, Nat.card T ^ k ≤ Threshold.height t ^ 40) : Threshold.Square T := by
  obtain ⟨t,l⟩ := s
  refine ⟨t,le_of_not_gt (fun h => ?_)⟩
  have u := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
  rw [←pow_mul] at u
  exact u.not_ge ((Nat.pow_le_pow_right Nat.card_pos p).trans l)

theorem five_six (lo : 5 ≤ finrank K V) (hi : finrank K V ≤ 6)
    (e : T ≃* Projectivization (fullGroup O)) : Threshold.Square T := by
  apply near_square (by decide : 2 ≤ 3)
  rcases hi.eq_or_lt with r|r
  · exact size_six r e
  obtain ⟨A⟩ := PolarIndex.chart O 2 (by omega)
  exact two_chart A e (by rw [show finrank K V = 5 by omega]; decide)

end QIso.Supplement.LowPolar
