import Supplement.Normalizer.LargeSection
import Supplement.Normalizer.Restriction
import Supplement.Normalizer.DeletedCycle
import Supplement.Normalizer.Descent
import Supplement.Nonalternating
import Supplement.Threshold.Central
import Quasigroup.PrimeBridgePull

/-!
# From a small centralizer to a small index

The order comparison preceding classification is essential. In particular
the classification is never invoked with an unproved dimension bound.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Moving Clifford Index
universe v

namespace Implementer

theorem before_classification {m u t g r a : ℕ} (pos : 0 < m) (size : u ≤ m)
    (big : m^40 < g) (rough : g ≤ m^2 * r^2) (ambient : g ≤ a * m^2)
    (count : a ≤ u * u^t) : 37 < t ∧ u^19 < r := by
  constructor
  · by_contra! h
    have e := ambient.trans (Nat.mul_le_mul_right _
      (count.trans (Nat.mul_le_mul size ((Nat.pow_le_pow_left size t).trans
        (Nat.pow_le_pow_right pos h)))))
    rw [←pow_succ',←pow_add] at e
    exact big.not_ge e
  by_contra! h
  have e := rough.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (h.trans (Nat.pow_le_pow_left size 19)) 2))
  rw [←pow_mul,←pow_add] at e
  exact big.not_ge e

variable {G D U : Type v} [Group G] [Finite G] [Field D] [Finite D]
  [AddCommGroup U] [Finite U] [Nontrivial U] [Module D U] {ρ : G →* AddAut U}

omit [Nontrivial U] in
/-- The field of the simple summand and the field on the displayed
natural space need not be identified. Each of the two charges fits
in the square root of the common size. -/
theorem field_support {K W : Type v} [Field K] [Finite K]
    [AddCommGroup W] [Finite W] [Module K W] (e : W ≃+ U)
    (lo : 35 < finrank K W) (hi : 35 < finrank D U) :
    Nat.card D * Nat.card K ^ 16 ≤ Nat.card U := by
  letI : FiniteDimensional D U := Module.Finite.of_finite
  letI : FiniteDimensional K W := Module.Finite.of_finite
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
  rw [mul_pow,←pow_mul,sq (Nat.card U)]
  apply Nat.mul_le_mul
  · rw [Module.natCard_eq_pow_finrank (K := D) (V := U)]
    exact Nat.pow_le_pow_right Nat.card_pos (by omega)
  rw [←Nat.card_congr e.toEquiv,Module.natCard_eq_pow_finrank (K := K) (V := W)]
  exact Nat.pow_le_pow_right Nat.card_pos (by omega)

/-- Count additive implementers already at the quadratic bound.
A field twist is paid only once. -/
theorem classified_cost (p : ℕ) [Fact p.Prime] [CharP D p]
    (q : Quasi G) (faith : Function.Injective ρ) (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (d : Dense ρ D) (dim : 35 < finrank D U)
    (choice : PermutationConstituent D ρ ∨ ExtendedNatural p D ρ lin) :
    Nat.card (Additive ρ) ≤ Nat.card U ^ 2 * Nat.card G := by
  rcases choice with ⟨I,_,σ,L,π,s⟩ | h
  · obtain ⟨F,m⟩ := s.model q faith d dim
    rw [sq,mul_assoc]
    exact (separate d lin).trans (Nat.mul_le_mul_left _ m.linear_count)
  obtain ⟨K,W,_,_,_,_,_,_,T,φ,e,n,eq,onto,hit⟩ := h.descend q d dim
  letI : Finite W := Finite.of_injective e e.injective
  have lo : 35 < finrank K W := by rwa [eq]
  have t := transported_count φ e hit d onto n lo (Deletion.moves q faith)
  have b := field_support e lo dim
  exact ((field_count d lin).trans (Nat.mul_le_mul_left _ t)).trans
    ((le_of_eq (by ring : Nat.card D * (Nat.card U * Nat.card K ^ 16 * Nat.card G) =
      Nat.card U * (Nat.card D * Nat.card K ^ 16) * Nat.card G)).trans
        (by rw [sq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ b)))

omit [Finite D] in
theorem classified_of (p : ℕ) [Fact p.Prime] [CharP D p]
    (q : Quasi G) (faith : Function.Injective ρ) (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (d : Dense ρ D) (dim : 35 < finrank D U)
    (choice : PermutationConstituent D ρ ∨ ExtendedNatural p D ρ lin) :
    Nat.card (Linear ρ D) ≤ Nat.card U ^ 2 * Nat.card G := by
  rcases choice with ⟨I,_,σ,L,π,s⟩ | h
  · obtain ⟨F,m⟩ := s.model q faith d dim
    exact m.linear_bound
  obtain ⟨K,W,_,_,_,_,_,_,T,φ,e,n,eq,onto,hit⟩ := h.descend q d dim
  letI : Finite W := Finite.of_injective e e.injective
  exact transported_bound φ e hit d onto n (eq.symm ▸ dim) (Deletion.moves q faith)

theorem classified (p : ℕ) [Fact p.Prime] [CharP D p] (classify : RepresentationInput.{v} p)
    (q : Quasi G) (faith : Function.Injective ρ) (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (d : Dense ρ D) (dim : 35 < finrank D U) (order : Nat.card U ^ 19 < Nat.card G) :
    Nat.card (Linear ρ D) ≤ Nat.card U ^ 2 * Nat.card G :=
  classified_of p q faith lin d dim (large_alternatives classify q faith lin d dim order)

omit [Finite G] in
theorem expense (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x) (d : Dense ρ D)
    (c : Nat.card (Linear ρ D) ≤ Nat.card U ^ 2 * Nat.card G)
    {m g : ℕ} (size : Nat.card U ≤ m) (ambient : g ≤ Nat.card (Additive ρ) * m^2) :
    g ≤ m^5 * Nat.card G := by
  have sep := separate d lin
  have h := sep.trans (Nat.mul_le_mul size
    (c.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size 2))))
  exact (ambient.trans (Nat.mul_le_mul_right _ h)).trans_eq (by ring)

theorem realized_bound (p : ℕ) [Fact p.Prime] [CharP D p] (classify : RepresentationInput.{v} p)
    (q : Quasi G) (faith : Function.Injective ρ) (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (d : Dense ρ D) {m g : ℕ} (pos : 0 < m) (size : Nat.card U ≤ m)
    (big : m^40 < g) (rough : g ≤ m^2 * Nat.card G^2)
    (ambient : g ≤ Nat.card (Additive ρ) * m^2) : g ≤ m^5 * Nat.card G := by
  have sep := separate d lin
  obtain ⟨dim,order⟩ := before_classification pos size big rough ambient
    (sep.trans (Nat.mul_le_mul_left _ (degree_bound ρ D)))
  have c := classified p classify q faith lin d (by omega) order
  exact expense lin d c size ambient

end Implementer

theorem LargeSection.rough {P : Type v} [Group P] [Finite P] {m : ℕ}
    (two : Factors.PairGeneration.{v}) {R : Subgroup P} [R.Normal] (q : Quasi R)
    (small : Nat.card (centralizer (R : Set P)) ≤ m^2) :
    Nat.card P ≤ m^2 * Nat.card R^2 := by
  letI := q.simple
  have b := (Index.aut_two two (Factors.PrimeBridge.nonabelian q)).trans
    (Nat.pow_le_pow_left (Nat.card_le_card_of_surjective _
      (QuotientGroup.mk'_surjective (center R))) 2)
  rw [mul_comm]
  exact (Threshold.ambient R q).trans (Nat.mul_le_mul b small)

theorem LargeSection.cheap {V : Type v} [AddCommGroup V] [Finite V] [Nontrivial V]
    {P : Type v} [Group P] [Finite P] (π : P →* AddAut V) (mono : Function.Injective π)
    (p : ℕ) [Fact p.Prime] [Module (ZMod p) V]
    (two : Factors.PairGeneration.{v}) (classify : RepresentationInput.{v} p)
    (irr : (motion π ⊤).Irreducible)
    (prim : (motion π ⊤).Primitive) (big : Nat.card V ^ 40 < Nat.card P)
    (h : LargeSection P (Nat.card V)) : Cheap P (Nat.card V) := by
  obtain ⟨R,n,q,central⟩ := h
  have rough := LargeSection.rough two q central
  have i : (motion π R).Irreducible := fun L h => irr L h
  have j : (motion π R).Primitive := fun I _ L _ b h => prim I L b h
  obtain ⟨D,U,_,_,_,_,_,_,_,ρ,faith,lin,d,size,amb⟩ :=
    Implementer.restriction π R i j mono p
  refine ⟨R,n,q,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := R))
  rw [index_mul_card]
  exact Implementer.realized_bound p classify q faith lin d Nat.card_pos size big rough
    (amb.trans (Nat.mul_le_mul_left _ central))

end QIso.Supplement
