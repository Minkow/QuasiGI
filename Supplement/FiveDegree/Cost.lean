import Supplement.FiveDegree.Quartic

/-!
# Converting the three degree bounds into order estimates

The prime-field bound has no semilinear factor. For the other
fields with trivial involution, an odd prime power below sixteen
is either prime or nine. A nontrivial twist contributes the full
width to the degree.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FiveDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}
open FullDegree Hyperbolic Index SmallDegree

open Primitive
variable {q a d : ℕ}

theorem from_power {e : ℕ} (u : 2^e ≤ d) (c : a ≤ d^(e+1)) (v : 0 < a) :
    lg a ≤ budget d := by
  have b := floor_bits u
  have s := monotone v c
  rw [lg_pow,Nat.cast_add,Nat.cast_one,add_comm (e:ℝ)] at s
  exact s.trans (mul_le_mul_of_nonneg_right (add_le_add_left b 1)
    (le_trans (by positivity) b))

theorem prime_log (h : 7 ≤ q) (u : (q-1)*q ≤ d) (c : a ≤ 3*(2*q^10)) (v : 0 < a) :
    25 ≤ d ∧ lg a ≤ budget d := by
  have l : 42 ≤ d := (show 42 ≤ 6*7 from le_rfl).trans
    ((Nat.mul_le_mul (by omega : 6 ≤ q-1) h).trans u)
  have t : q^5 ≤ (q-1)^6 := by
    have b := Nat.pow_le_pow_left (by omega : 3*q ≤ 4*(q-1)) 5
    rw [mul_pow,mul_pow] at b
    have w := Nat.mul_le_mul_right ((q-1)^5) (by omega : 4^5 ≤ 3^5*(q-1))
    rw [mul_assoc,mul_comm (q-1) ((q-1)^5),←pow_succ] at w
    exact Nat.le_of_mul_le_mul_left (b.trans w) (by decide)
  have g : q^11 ≤ d^6 := by
    apply le_trans _ (Nat.pow_le_pow_left u 6)
    rw [mul_pow,show 11 = 5+6 from rfl,pow_add]
    exact Nat.mul_le_mul_right _ t
  refine ⟨by omega,from_power (e := 5) (by omega) (c.trans (le_trans ?_ g)) v⟩
  rw [←mul_assoc,pow_succ' q 10,show 3*2 = 6 by decide]
  exact Nat.mul_le_mul_right _ (by omega)

theorem odd_log (h : 16 ≤ q) (u : q*(q+1) ≤ 2*d) (c : a ≤ 3*((q-1)*(2*q^10)))
    (v : 0 < a) : 25 ≤ d ∧ lg a ≤ budget d := by
  have z : q^2 ≤ 2*d := (show q^2 ≤ q*(q+1) by rw [sq]; gcongr; omega).trans u
  have l := (Nat.pow_le_pow_left h 2).trans z
  have e : q^3 ≤ d^2 := by
    have k := Nat.pow_le_pow_left z 2
    rw [←pow_mul,mul_pow,show 2*2 = 3+1 from rfl,pow_succ'] at k
    exact Nat.le_of_mul_le_mul_left
      ((Nat.mul_le_mul_right (q^3) (by omega : 2^2 ≤ q)).trans k) (by decide)
  have t : q^12 ≤ d^8 := by
    simpa only [←pow_mul] using Nat.pow_le_pow_left e 4
  refine ⟨by omega,from_power (e := 7) (by omega) (c.trans (le_trans ?_ t)) v⟩
  calc
    _ ≤ 3*(q*(2*q^10)) := by gcongr; omega
    _ = 6*q^11 := by ring
    _ ≤ q*q^11 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem nine_log (l : 45 ≤ d) (c : a ≤ 3*(2*(2*9^10))) (v : 0 < a) : lg a ≤ budget d :=
  compare_powers (r := 15) (k := 82) (s := 3) (t := 106) (by decide) (by decide)
    ((show 2^82 ≤ 45^15 by decide).trans (Nat.pow_le_pow_left l _))
    ((Nat.pow_le_pow_left c _).trans (by decide)) (by decide) v

theorem twist_log {w : ℕ} (h : 9 ≤ q) (m : 3 ≤ w)
    (u : (q-1)*(q*w)+q ≤ d) (c : a^2 ≤ q^34) (v : 0 < a) :
    25 ≤ d ∧ lg a ≤ budget d := by
  have l := (Nat.mul_le_mul (by omega : 8 ≤ q-1) (Nat.mul_le_mul h m)).trans
    (le_trans (Nat.le_add_right _ _) u)
  have t : q^2 ≤ d := by
    apply le_trans _ u
    rw [sq,show q*q = (q-1)*q+q by rw [←add_one_mul,Nat.sub_add_cancel (by omega : 1 ≤ q)]]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))) _
  have b : a^2 ≤ d^17 := c.trans (by simpa only [←pow_mul] using Nat.pow_le_pow_left t 17)
  have r := monotone (pow_pos v _) b
  have e := floor_bits (k := 15) (n := d^2)
    ((show 2^15 ≤ 216^2 by decide).trans (Nat.pow_le_pow_left (by omega : 216 ≤ d) _))
  rw [lg_pow,lg_pow] at r
  rw [lg_pow] at e
  norm_num at r e
  refine ⟨by omega,?_⟩
  unfold budget
  linarith [mul_le_mul_of_nonneg_right e (by linarith : 0 ≤ lg d)]

end QIso.Supplement.FiveDegree
