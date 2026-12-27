import Supplement.RankTwo.Linear
import Supplement.RankTwo.Product

/-!
# The symplectic degree bound

In any faithful action of the central quotient a translation
moves some point. A supported character either descends to
the complementary space or has a nontrivial scalar restriction.
The latter alternative forces characteristic two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.RankTwo
open Module Submodule Isometry Recognition
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {T : Type w} [Group T]

open FullDegree PolarPair Hyperbolic Index
variable [Finite K] [Finite V]

theorem degree (d : finrank K V = 4) (s : LowPolar.SplitCase O)
    (q : 2 < Nat.card K) (h : Flat O) {X : Type w} [Finite X]
    (ρ : Projectivization (fullGroup O) →* Equiv.Perm X) (k : Function.Injective ρ) :
    Nat.card K ^ 2 ≤ 1 + Nat.card X := by
  have hi : PolarRange O := .inr ⟨d,s,q⟩
  obtain ⟨P⟩ := PolarIndex.pair O (by omega)
  have b : finrank K P.part.rest = 2 := by have := P.rank; omega
  rw [←b,←Module.natCard_eq_pow_finrank (K := K) (V := P.part.rest)]
  letI := Implementer.finiteLinear K V
  let π := QuotientGroup.mk' (Subgroup.center (Recognition.Derived O))
  letI := MulAction.compHom X (ρ.comp π)
  obtain ⟨x,r⟩ := Index.moved (X := X) (visible P hi) (faithful_quotient ρ k)
  obtain ⟨Z,_,_,c,χ,n⟩ := Index.find (class_two P) x r
  by_cases a : Constant P χ.val
  · exact (linear P hi h c χ a n).trans (Nat.le_add_left _ _)
  have t : (2 : K) = 0 := by
    by_contra m
    exact a (FullDegree.constant P hi (Or.inr m) χ.val)
  exact product P hi h q t c χ a

end QIso.Supplement.RankTwo
