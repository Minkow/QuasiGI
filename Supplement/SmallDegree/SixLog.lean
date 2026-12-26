import Supplement.SmallDegree.Shape
import Supplement.Index.LogBounds

/-!
# Order comparisons in six dimensions

Above field size five the uniform degree estimate suffices.
For smaller fields the comparisons use integer powers, retaining
the factor of three for the semilinear subgroup index.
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

open Primitive
variable {q a d : ℕ}

theorem larger (h : 6 ≤ q) (u : (q-1)*q^2 ≤ d) (c : a^2 ≤ q^46) (v : 0 < a) :
    25 ≤ d ∧ lg a ≤ budget d := by
  have l : 180 ≤ d := (show 180 ≤ 5*6^2 by decide).trans
    ((Nat.mul_le_mul (by omega : 5 ≤ q-1) (Nat.pow_le_pow_left h _)).trans u)
  have t : q^3 ≤ (q-1)^4 := by
    have b := Nat.pow_le_pow_left (by omega : 2*q ≤ 3*(q-1)) 3
    rw [mul_pow,mul_pow] at b
    have w := Nat.mul_le_mul_right ((q-1)^3) (by omega : 3^3 ≤ 2^3*(q-1))
    rw [mul_assoc, mul_comm (q-1) ((q-1)^3),←pow_succ] at w
    exact Nat.le_of_mul_le_mul_left (b.trans w) (by decide)
  have g : q^11 ≤ d^4 := by
    apply le_trans _ (Nat.pow_le_pow_left u 4)
    rw [mul_pow,←pow_mul,show 11 = 3+2*4 from rfl,pow_add]
    exact Nat.mul_le_mul_right _ t
  have b := monotone (pow_pos (by omega : 0 < q) 11) g
  have r := monotone (pow_pos v _) c
  have e := floor_bits (k := 37) (n := d^5)
    ((show 2^37 ≤ 180^5 by decide).trans (Nat.pow_le_pow_left l _))
  rw [lg_pow,lg_pow] at b r
  rw [lg_pow] at e
  norm_num at b r e
  refine ⟨by omega,?_⟩
  unfold budget
  linarith [mul_le_mul_of_nonneg_right e (by linarith : 0 ≤ lg d)]

theorem wide_small (h : 81 ≤ d) (c : a^2 ≤ 4^46) (v : 0 < a) : lg a ≤ budget d :=
  compare_powers (r := 3) (k := 19) (s := 2) (t := 92) (by decide) (by decide)
    ((show 2^19 ≤ 81^3 by decide).trans (Nat.pow_le_pow_left h _))
    (c.trans (by decide)) (by decide) v

theorem narrow_three (h : 30 ≤ d) (c : a ≤ 3*narrowSix 3) (v : 0 < a) : lg a ≤ budget d :=
  compare_powers (r := 21) (k := 103) (s := 20) (t := 579) (by decide) (by decide)
    ((show 2^103 ≤ 30^21 by decide).trans (Nat.pow_le_pow_left h _))
    ((Nat.pow_le_pow_left c _).trans (by rw [show 579 = 193*3 from rfl,pow_mul]; decide))
    (by decide) v

theorem narrow_four (h : 52 ≤ d) (c : a ≤ 3*(3*narrowSix 4)) (v : 0 < a) : lg a ≤ budget d :=
  compare_powers (r := 3) (k := 17) (s := 4) (t := 151) (by decide) (by decide)
    ((show 2^17 ≤ 52^3 by decide).trans (Nat.pow_le_pow_left h _))
    ((Nat.pow_le_pow_left c _).trans (by decide)) (by decide) v

theorem five_log (h : 100 ≤ d) (c : a^2 ≤ 3^2 * 5^42) (v : 0 < a) : lg a ≤ budget d :=
  compare_powers (r := 8) (k := 53) (s := 2) (t := 101) (by decide) (by decide)
    ((show 2^53 ≤ 100^8 by decide).trans (Nat.pow_le_pow_left h _))
    (c.trans (by decide)) (by decide) v

end QIso.Supplement.SmallDegree
