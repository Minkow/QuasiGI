import Supplement.SmallDegree.Three
import Supplement.SmallDegree.SixLog
import Supplement.FullDegree.Conclusion

/-!
# The six-space above the binary field, except at order four

Prime scalars remove the field factor at orders three and five.
The ternary alternating case uses the full residual space, and
the other ternary models use the singular-level order bound.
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

open Primitive Factors
variable [Finite K] [Finite V] {X : Type w} [Finite X]

theorem uniform (d : finrank K V = 6)
    (ρ : Projectivization (fullGroup O) →* Equiv.Perm X) (k : Function.Injective ρ) :
    (Nat.card K-1) * Nat.card K^2 ≤ Nat.card X := by
  have q : 2 ≤ Nat.card K := Finite.one_lt_card
  have e : Nat.card K - 1 + 1 = Nat.card K := by omega
  have a := FullDegree.six (by omega) e.le ρ k
  rw [d,e,show 6-3 = 2+1 from rfl,pow_succ,←mul_assoc,mul_comm (Nat.card K) (Nat.card X)] at a
  exact Nat.le_of_mul_le_mul_right a Nat.card_pos

theorem six_other (d : finrank K V = 6) (q : 3 ≤ Nat.card K) (h : Nat.card K ≠ 4)
    (ρ : Projectivization (fullGroup O) →* Equiv.Perm X) (k : Function.Injective ρ) :
    25 ≤ Nat.card X ∧ bits (MulAut (Projectivization (fullGroup O))) ≤ budget (Nat.card X) := by
  letI := Implementer.finiteLinear K V
  have u := uniform d ρ k
  have m := polar_order O (by omega)
  rw [d] at m
  by_cases l : 6 ≤ Nat.card K
  · exact larger l u m Nat.card_pos
  have p : (Nat.card K).Prime := by
    rcases (by omega : Nat.card K = 3 ∨ Nat.card K = 5) with e|e <;> rw [e] <;> decide
  have c := prime_order p (by omega) O
  by_cases t : Nat.card K = 5
  · rw [t] at u
    have a := (Nat.pow_le_pow_left c 2)
    rw [mul_pow] at a
    have b := a.trans (Nat.mul_le_mul_left _ (isom_bits O))
    rw [d,t] at b
    exact ⟨by omega,five_log u b Nat.card_pos⟩
  have r : Nat.card K = 3 := by omega
  have b := six_three d r ρ k
  refine ⟨by omega,?_⟩
  by_cases f : Flat O
  · have g := flat_odd (by omega) f (prime_odd p q) ρ k
    rw [d,r] at g
    exact wide_small g (m.trans (Nat.pow_le_pow_left (by omega) _)) Nat.card_pos
  have e := six_top (width_one (prime_fixed p O.s.σ) f) d
  rw [r] at e
  exact narrow_three b (c.trans (Nat.mul_le_mul_left _ e)) Nat.card_pos

end QIso.Supplement.SmallDegree
