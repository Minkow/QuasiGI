import Supplement.SmallDegree.Marked
import Supplement.SmallDegree.BeyondTwo
import Supplement.SmallDegree.Flat
import Supplement.SmallDegree.Refinements
import Supplement.Index.LogBounds

/-!
# The binary eight-dimensional budget

Count the whole abstract automorphism group. The action on the
point set need only be faithful on the projective derived group.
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

theorem binary (O : Model K V) (d : finrank K V = 8) (q : Nat.card K = 2)
    (ρ : Projectivization (fullGroup O) →* Equiv.Perm X) (k : Function.Injective ρ) :
    25 ≤ Nat.card X ∧ bits (MulAut (Projectivization (fullGroup O))) ≤ budget (Nat.card X) := by
  letI := Implementer.finiteLinear K V
  let T := Recognition.Derived O
  let π := QuotientGroup.mk' (Subgroup.center T)
  letI := MulAction.compHom X (ρ.comp π)
  have c : (MulAction.toPermHom T X).ker ≤ Subgroup.center T := faithful_quotient ρ k
  by_cases h : Flat O
  · have r := SmallDegree.flat d q h c
    exact ⟨by omega,compare_powers (r := 3) (s := 3) (k := 17) (t := 113) (by decide) (by decide)
      ((show 2^17 ≤ 54^3 by decide).trans (Nat.pow_le_pow_left r _))
      ((Nat.pow_le_pow_left (eight O d q) _).trans (by decide)) (by decide) Nat.card_pos⟩
  have m : O.marked = true := by
    by_contra b
    apply h
    exact fun x => ⟨binary_self O q x,by rw [(O.plain (Bool.eq_false_iff.mpr b)).1]; rfl⟩
  obtain ⟨P⟩ := PolarIndex.pair O (by omega)
  have r := marked P d q m h c
  exact ⟨by omega,compare_powers (r := 8) (s := 1) (k := 41) (t := 31) (by decide) (by decide)
    ((show 2^41 ≤ 36^8 by decide).trans (Nat.pow_le_pow_left r _))
    (by rw [pow_one]; exact eight_marked d q m) (by decide) Nat.card_pos⟩

end QIso.Supplement.SmallDegree
