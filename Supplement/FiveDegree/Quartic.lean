import Supplement.FiveDegree.Odd
import Supplement.FiveDegree.Fields
import Supplement.FiveDegree.Width
import Supplement.Index.LogBounds

/-!
# Five coordinates over the field of order four

The singleton at the end of the flag contributes at most
three isometries. Excluding the zero vector at both previous
stages leaves enough room for all field and graph factors.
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

variable [Finite K] [Finite V]

theorem quartic_order (O : Model K V) (d : finrank K V = 5)
    (q : Nat.card K = 4) (w : width O = 2) :
    Nat.card (MulAut (Projectivization (fullGroup O))) ≤
      3 * (2 * (495 * (128 * (27 * (8 * 3))))) := by
  obtain ⟨P⟩ := PolarIndex.pair O (by omega)
  have t : finrank K P.part.rest = 3 := by have := P.rank; omega
  obtain ⟨Q⟩ := PolarIndex.pair P.residual (by omega)
  have u : finrank K Q.part.rest = 1 := by have := Q.rank; omega
  have w' : width P.residual = 2 := w
  have e : Nat.card (Shell P.residual 0) = 28 := by
    rw [singular_count Q,one_null _ u,t,q,w']
    decide
  have b : Nat.card (Shell O 0) = 496 := by
    rw [singular_count P,e,d,q,w]
    decide
  have c := axis_general Q.residual u
  rw [q] at c
  have r := peel_nonzero Q
  rw [e,t,q,w'] at r
  have z := peel_nonzero P
  rw [b,d,q,w] at z
  apply (quadratic_field (Or.inl q) O (by omega)).trans
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (z.trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (r.trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ c)))))))

open Primitive

theorem quartic_log {a d : ℕ} (u : 28 ≤ d)
    (c : a ≤ 3 * (2 * (495 * (128 * (27 * (8 * 3)))))) (v : 0 < a) :
    lg a ≤ budget d :=
  compare_powers (r := 31) (k := 149) (s := 9) (t := 251) (by decide) (by decide)
    ((show 2^149 ≤ 28^31 by decide).trans (Nat.pow_le_pow_left u _))
    ((Nat.pow_le_pow_left c _).trans (by decide)) (by decide) v

end QIso.Supplement.FiveDegree
