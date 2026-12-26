import Supplement.Index.AllLinear
import Supplement.Index.SmallActions
import Supplement.SmallDegree.Quartic
import Supplement.FiveDegree.Conclusion

/-!
# The almost simple estimate from dimension five

The automorphism group already meets the small-action bound on
six binary coordinates and in dimension five over small prime
fields. Otherwise use the degree on the inner subgroup.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index
open Module Isometry Sesqui Primitive Factors
universe u
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Finite K] [Finite V]
  {J : Subgroup (V ≃ₗ[K] V)} {X : Type u} [Finite X]

theorem low_model (r : Classical K V J) (n : 5 ≤ finrank K V) (l : finrank K V ≤ 6)
    (ρ : Projectivization J →* Equiv.Perm X) (k : Function.Injective ρ) :
    bits (MulAut (Projectivization J)) ≤ 26 ∨
      25 ≤ Nat.card X ∧ bits (MulAut (Projectivization J)) ≤ budget (Nat.card X) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank K V)
  rcases r.presentation with h|⟨O,h⟩
  · subst J
    exact Or.inr (ordinary_bound (by omega : 4 < finrank K V) ρ k)
  subst J
  by_cases z : finrank K V = 5
  · exact FiveDegree.bound z ρ k
  have d : finrank K V = 6 := by omega
  by_cases p : 3 ≤ Nat.card K
  · by_cases t : Nat.card K = 4
    · exact Or.inr (SmallDegree.six_four d t ρ k)
    exact Or.inr (SmallDegree.six_other d p t ρ k)
  letI := Implementer.finiteLinear K V
  have l : 2 ≤ Nat.card K := Finite.one_lt_card
  have b := polar_order O (by omega)
  rw [show Nat.card K = 2 by omega,d] at b
  have z := monotone (pow_pos Nat.card_pos _) b
  rw [lg_pow,lg_pow,show lg 2 = 1 by simp [lg]] at z
  norm_num at z
  left
  change lg (Nat.card (MulAut (Projectivization (fullGroup O)))) ≤ 26
  linarith

end QIso.Supplement.Index

namespace QIso.Supplement
open Module Primitive Factors
universe u

theorem ClassicalFrom.order_bound {T X : Type u} [Group T] [Finite X] (c : ClassicalFrom 5 T)
    (ρ : T →* Equiv.Perm X) (k : Function.Injective ρ) :
    bits (MulAut T) ≤ 26 ∨ 25 ≤ Nat.card X ∧ bits (MulAut T) ≤ budget (Nat.card X) := by
  by_cases h : ClassicalFrom 7 T
  · exact Or.inr (h.order ρ k)
  obtain ⟨K,V,_,_,_,_,_,J,r,m,⟨e⟩⟩ := c
  have n : finrank K V ≤ 6 := by
    by_contra a
    exact h ⟨K,V,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      J,r,by omega,⟨e⟩⟩
  unfold bits
  rw [Nat.card_congr (MulAut.congr e).toEquiv]
  exact Index.low_model r m n (ρ.comp e.symm.toMonoidHom) (k.comp e.symm.injective)

theorem ClassicalFrom.component {T X : Type u} [Group T] [Finite T] [IsSimpleGroup T] [Finite X]
    (c : ClassicalFrom 5 T) (na : Diagonal.Nonabelian T)
    (J : Subgroup (MulAut T)) (h : ContainsInner J)
    (ρ : J →* Equiv.Perm X) (k : Function.Injective ρ) :
    ComponentCost (Nat.card X) (bits J) := by
  let r := ρ.comp (Primitive.inside h)
  have i : Function.Injective r := k.comp (inside_injective h na)
  have b : bits J ≤ bits (MulAut T) := monotone Nat.card_pos J.card_le_card_group
  rcases c.order_bound r i with t|⟨d,t⟩
  · exact Index.small_action ρ k (degree na r i) (b.trans t)
  exact ⟨fun _ => b.trans t,fun _ => False.elim (by omega)⟩

end QIso.Supplement
