import Supplement.FiveDegree.Lower

/-!
# Faithful permutation degrees in dimension five

Choose a character once from a proper translation stabilizer.
Each of the three comparisons uses the same labeled subset of
the three-dimensional residual space.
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

omit [Finite K] in
theorem not_flat (O : Model K V) (d : finrank K V = 5) : ¬ Flat O := by
  intro h
  obtain ⟨n,m,_⟩ := FullDegree.split h
  omega

theorem degree (d : finrank K V = 5) {X : Type w} [Finite X]
    (ρ : Projectivization (fullGroup O) →* Equiv.Perm X) (k : Function.Injective ρ) :
    ((Nat.card K).Prime → (Nat.card K-1)*Nat.card K ≤ Nat.card X) ∧
    ((∀ c, O.s.σ c = c) → Nat.card K * (Nat.card K + 1) ≤ 2 * Nat.card X) ∧
    (Twisted O.s → (Nat.card K-1)*(Nat.card K*width O) + Nat.card K ≤ Nat.card X) := by
  obtain ⟨P⟩ := PolarIndex.pair O (by omega)
  letI := Implementer.finiteLinear K V
  let π := QuotientGroup.mk' (Subgroup.center (Recognition.Derived O))
  letI := MulAction.compHom X (ρ.comp π)
  obtain ⟨x,s⟩ := Index.moved (X := X) (visible P (.inl (by omega))) (faithful_quotient ρ k)
  obtain ⟨Z,_,_,c,χ,n⟩ := Index.find (class_two P) x s
  have a := not_flat O d
  obtain ⟨g,l,b,z,m,h⟩ := supported_label P (by omega) a χ c n
  exact ⟨fun p => prime_rows P d p c l b m h,
    fun f => ordinary P d f (width_one f a) c l b m h,
    fun t => twisted P d t c l b m h⟩

end QIso.Supplement.FiveDegree
