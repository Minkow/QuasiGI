import Supplement.Mirror.Four
import Supplement.Mirror.Ternary
import Supplement.Pivot.Symplectic
import Supplement.FullDegree.Binary

/-!
# The last four- and five-dimensional cases

In dimension five an untwisted form over a small field must
be ternary. Its final nonsingular line forces symmetry even for
a model given without a quadratic marking.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Mirror
open Module Submodule Isometry PolarPair Recognition
open Polar hiding step
open FullDegree
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O} {x y w u v' : V} {t d c a b : K}
  {H : Subgroup (V ≃ₗ[K] V)} {g h f j : V ≃ₗ[K] V}

variable [Finite K] [Finite V] {T : Type v} [Group T] [IsSimpleGroup T]

omit [Finite V] in
theorem small_field (r : ¬ FixedPair.Enough O.s) (t : ∀ a, O.s.σ a = a) :
    Nat.card K = 2 ∨ Nat.card K = 3 := by
  have k := LowPolar.field_size O.s t
  have m : 1 < Nat.card K := Finite.one_lt_card
  unfold FixedPair.Enough at r
  omega

omit [Finite V] [Finite K] in
theorem no_long (k : (2 : K) ≠ 0) (t : ∀ a, O.s.σ a = a) (p : -O.s.η = 1) :
    FixedPair.NoLong O := by
  intro a b
  have r := b.equation
  rw [t,neg_eq_iff_eq_neg.mp p,mul_neg,mul_one] at r
  exact (mul_eq_zero.mp (show (2 : K)*a = 0 by
    rw [two_mul,←eq_neg_iff_add_eq_zero]; exact r)).resolve_left k

theorem odd (d : finrank K V = 5) (r : Nat.card K = 3)
    (t : ∀ a, O.s.σ a = a) (e : T ≃* Projectivization (fullGroup O)) :
    ∃ x y : T, Subgroup.closure {x,y} = ⊤ := by
  obtain ⟨P⟩ := PolarIndex.pair O (by omega)
  have l : finrank K P.part.rest = 3 := by have := P.rank; omega
  obtain ⟨k,a,z,p⟩ := equal_lengths P.residual l r t
  have y : (Nat.card K).Prime := by rw [r]; decide
  have v := SmallDegree.prime_odd y (by omega)
  have n : (-1 : K) ≠ 1 := by
    intro h
    apply v
    rw [←one_add_one_eq_two,←eq_neg_iff_add_eq_zero,h]
  exact five (Or.inl d.ge) p l (fun _ => v) n (by rw [t,neg_mul_neg,one_mul])
    (prime y _) (Or.inl (no_long v t k)) e

theorem five_small (d : finrank K V = 5) (r : ¬ FixedPair.Enough O.s)
    (e : T ≃* Projectivization (fullGroup O)) :
    ∃ x y : T, Subgroup.closure {x,y} = ⊤ := by
  by_cases q : Hyperbolic.Twisted O.s
  · exact five_unitary d q r e
  have t : ∀ a, O.s.σ a = a := fun a => Classical.byContradiction (fun k => q ⟨a,k⟩)
  rcases small_field r t with m|m
  · have b := binary_even O m
    rw [d] at b
    exact (Nat.not_even_bit1 2 b).elim
  exact odd d m t e

theorem four_small (d : finrank K V = 4) (s : LowPolar.SplitCase O)
    (k : 2 < Nat.card K) (r : ¬ FixedPair.Enough O.s)
    (e : T ≃* Projectivization (fullGroup O)) :
    ∃ x y : T, Subgroup.closure {x,y} = ⊤ := by
  have hi : PolarRange O := Or.inr ⟨d,s,k⟩
  obtain ⟨P⟩ := LowPolar.split_pair s (by omega)
  rcases s with u|u
  · exact four hi d u r e
  have f : Flat O := fun y => O.vanishes (u y)
  have o := small_field r (RankTwo.identity P f)
  exact Pivot.ternary d f (by omega) e

end QIso.Supplement.Mirror
