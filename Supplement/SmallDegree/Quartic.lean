import Supplement.SmallDegree.Conjugate
import Supplement.SmallDegree.BeyondTwo

/-!
# The six-space over the field of four elements

A nonconstant character along the scalar fibres supplies at least
one character per residual direction. For a nonalternating model
the level recurrence retains the zero coordinate even at width one.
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

variable [Finite V] [Finite K] {X : Type w} [Finite X]

theorem flat_directions (hi : 6 ≤ finrank K V) (h : Flat O) (q : 2 < Nat.card K)
    (ρ : Projectivization (fullGroup O) →* Equiv.Perm X) (k : Function.Injective ρ) :
    Nat.card K ^ (finrank K V - 2) ≤ 1 + (Nat.card K - 1) * Nat.card X := by
  obtain ⟨P⟩ := PolarIndex.pair O (by omega)
  letI := Implementer.finiteLinear K V
  let π := QuotientGroup.mk' (Subgroup.center (Recognition.Derived O))
  letI := MulAction.compHom X (ρ.comp π)
  obtain ⟨x,s⟩ := Index.moved (X := X) (visible P (.inl (by omega))) (faithful_quotient ρ k)
  obtain ⟨Z,_,_,c,χ,n⟩ := Index.find (class_two P) x s
  by_cases a : Constant P χ.val
  · obtain ⟨y,_,b⟩ := level P hi c χ a n
    exact ((flat_shell P h y).trans b).trans
      ((Nat.le_mul_of_pos_left _ (by omega : 0 < Nat.card K-1)).trans (Nat.le_add_left _ _))
  have b := direction_count P (by omega) c χ (new_label P (.inl (by omega)) h q χ a)
  rw [Module.natCard_eq_pow_finrank (K := K) (V := P.part.rest),
    show finrank K P.part.rest = finrank K V - 2 by have := P.rank; omega] at b
  exact b

open Primitive Factors

theorem six_four (d : finrank K V = 6) (q : Nat.card K = 4)
    (ρ : Projectivization (fullGroup O) →* Equiv.Perm X) (k : Function.Injective ρ) :
    25 ≤ Nat.card X ∧ bits (MulAut (Projectivization (fullGroup O))) ≤ budget (Nat.card X) := by
  letI := Implementer.finiteLinear K V
  have m := polar_order O (by omega)
  rw [d,q] at m
  by_cases h : Flat O
  · have a := flat_directions (by omega) h (by omega) ρ k
    rw [q,d] at a
    exact ⟨by omega,wide_small (by omega) m Nat.card_pos⟩
  obtain ⟨P,y,_,b⟩ := shell_bound (by omega) (Or.inl h) ρ k
  have t : finrank K P.part.rest = 4 := by have := P.rank; omega
  have l := (level_floor (O := P.residual) (Or.inl (by omega)) y).trans b
  have r : width P.residual = width O := rfl
  rw [r,t,q] at l
  by_cases e : width O = 1
  · have p := six_top e d
    have g := from_five O (by omega)
    rw [Nat.card_units,q] at g
    rw [q] at p
    exact ⟨by omega,narrow_four (by omega)
      (g.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ p))) Nat.card_pos⟩
  have := width_pos O
  exact ⟨by omega,wide_small (by omega) m Nat.card_pos⟩

end QIso.Supplement.SmallDegree
