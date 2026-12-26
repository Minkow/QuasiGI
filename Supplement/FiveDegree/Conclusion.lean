import Supplement.FiveDegree.Degree
import Supplement.FiveDegree.Cost

/-!
# The almost simple estimate in dimension five

A small automorphism group can be charged on the actual
permutation action. In every other case the degree already
exceeds the threshold for the ordinary logarithmic estimate.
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

open Primitive Factors
variable [Finite K] [Finite V]

theorem bound (d : finrank K V = 5) {X : Type w} [Finite X]
    (ρ : Projectivization (fullGroup O) →* Equiv.Perm X) (k : Function.Injective ρ) :
    bits (MulAut (Projectivization (fullGroup O))) ≤ 26 ∨
      25 ≤ Nat.card X ∧ bits (MulAut (Projectivization (fullGroup O))) ≤ budget (Nat.card X) := by
  letI := Implementer.finiteLinear K V
  obtain ⟨a,b,c⟩ := degree d ρ k
  have l : 2 ≤ Nat.card K := Finite.one_lt_card
  obtain ⟨P⟩ := PolarIndex.pair O (by omega)
  by_cases t : Twisted O.s
  · right
    have r := width_square P t
    have u := c t
    by_cases z : 3 ≤ width O
    · have hi : 9 ≤ Nat.card K := by rw [r]; exact Nat.pow_le_pow_left z 2
      have e := polar_order O (by omega)
      rw [d] at e
      exact twist_log hi z u e Nat.card_pos
    have w : width O = 2 := by
      by_contra n
      have := Nat.pow_le_pow_left (by omega : width O ≤ 1) 2
      omega
    have q : Nat.card K = 4 := by rw [r,w]; decide
    rw [q,w] at u
    exact ⟨by omega,quartic_log u (quartic_order O d q w) Nat.card_pos⟩
  have f : ∀ x, O.s.σ x = x := fun x => Classical.byContradiction (fun n => t ⟨x,n⟩)
  have m := thin_five O d f (width_one f (not_flat O d))
  by_cases p : (Nat.card K).Prime
  · have e := (prime_order p (by omega) O).trans (Nat.mul_le_mul_left _ m)
    by_cases h : 7 ≤ Nat.card K
    · exact Or.inr (prime_log h (a p) e Nat.card_pos)
    have s : Nat.card K ≤ 5 := by
      by_contra! j
      have q : Nat.card K = 6 := by omega
      exact (by decide : ¬ Nat.Prime 6) (q ▸ p)
    have w := e.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left s _)))
    have v := monotone Nat.card_pos (w.trans (by decide : 3*(2*5^10) ≤ 2^26))
    rw [lg_pow,show lg 2 = 1 by simp [lg],mul_one] at v
    norm_num at v
    exact Or.inl v
  right
  have h : finrank K P.part.rest = 3 := by have := P.rank; omega
  obtain ⟨Q⟩ := PolarIndex.pair P.residual (by omega)
  have x := PolarIndex.odd_line Q.residual (by have := Q.rank; omega) f
  have u := b f
  rcases odd_size x.1 p with q|q
  · have w := (quadratic_field (Or.inr q) O (by omega)).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ m))
    rw [q] at w u
    exact ⟨by omega,nine_log (by omega) w Nat.card_pos⟩
  have y := (from_five O (by omega)).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ m))
  rw [Nat.card_units] at y
  exact odd_log q u y Nat.card_pos

end QIso.Supplement.FiveDegree
