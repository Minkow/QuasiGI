import Supplement.Threshold.Tests

/-!
# Order exponents from projective degree bounds

Use the fixed floor on height for a projective line. For polar
sections the loss of a factor 16/15 per power costs at most two
field powers in the square test.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Sections
open Module Subgroup Overlap
universe u v w
variable {G : Type v} [Group G] {T : Type w} [Group T]

variable {q r h e : ℕ}

theorem polar_power (lo : 2 ≤ q) (c : 15 * q^r ≤ 16 * h) (margin : e+2 ≤ r*20) :
    q^e ≤ h^20 := by
  have l := Nat.pow_le_pow_left c 20
  rw [mul_pow,mul_pow,←pow_mul] at l
  have a : 16^20 ≤ 15^20*q^2 :=
    (show 16^20 ≤ 15^20*2^2 by norm_num).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo 2))
  have pos : 0 < q := by omega
  refine Nat.le_of_mul_le_mul_left (c := 15^20*q^2) ?_ (by positivity)
  rw [mul_assoc,←pow_add,add_comm 2]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) margin)).trans
    (l.trans (Nat.mul_le_mul_right _ a))

theorem line_power (hi : 2^40 ≤ h) (c : q ≤ 2*h) : q^19 ≤ h^20 := by
  have a : 2^19 ≤ h := (Nat.pow_le_pow_right (by decide) (by decide : 19 ≤ 40)).trans hi
  exact (Nat.pow_le_pow_left c 19).trans (by
    rw [mul_pow,pow_succ' h 19]
    exact Nat.mul_le_mul_right _ a)

variable [Nontrivial G]

theorem base (G : Type v) [Group G] [Nontrivial G] :
    2^40 ≤ Threshold.height (1 : G) := le_max_left _ _

theorem mu (G : Type v) [Group G] [Nontrivial G] :
    leastIndex G ≤ Threshold.height (1 : G) := le_trans (le_max_left _ _) (le_max_right _ _)

def Fits (G : Type v) [Group G] [Nontrivial G] (q e : ℕ) :=
  q^e ≤ Threshold.height (1 : G)^20

theorem Fits.square (a : Fits G q e) (order : Nat.card G ≤ q^e) : Threshold.Square G :=
  ⟨1,order.trans a⟩

theorem Fits.test (a : Fits G q e) (order : Nat.card (MulAut G) ≤ q^(e*2)) :
    Threshold.Test G := by
  refine ⟨1,order.trans ?_⟩
  rw [pow_mul]
  exact (Nat.pow_le_pow_left a 2).trans_eq (pow_mul _ 20 2).symm

theorem Fits.weaken (a : Fits G q e) (lo : 0 < q) (c : r ≤ e) : Fits G q r :=
  (Nat.pow_le_pow_right lo c).trans a

theorem small [Finite G] (h : Nat.card G ≤ 2^40) : Threshold.Test G := by
  have l : Nat.log 2 (Nat.card G) ≤ 40 :=
    (Nat.log_mono_right h).trans_eq (Nat.log_pow (by decide) _)
  exact ⟨1,(Index.aut_log G).trans ((Nat.pow_le_pow_right Nat.card_pos l).trans
    (Nat.pow_le_pow_left (h.trans (base G)) _))⟩

end QIso.Supplement.Sections
