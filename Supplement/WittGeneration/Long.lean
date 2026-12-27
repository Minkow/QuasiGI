import Supplement.WittGeneration.Index

/-!
# A nontransitive subgroup with a long cycle fixes a letter

A nontrivial orbit of the prime subgroup leaves room for
at most one more letter. The complement of the larger orbit
is invariant under the full acting group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X]
variable [Finite X] [FaithfulSMul G X]

theorem long_orbit (s : Nat.card X ≤ 24) (b : 23 ∣ Nat.card G) [Finite G] :
    IsPretransitive G X ∨ (Fix (⊤ : Subgroup G) X).Nonempty := by
  obtain ⟨g,h⟩ := exists_prime_orderOf_dvd_card' 23 b
  have u : ∃ y : X, g • y ≠ y := by
    by_contra! t
    have z : g = 1 := eq_of_smul_eq_smul fun y : X => (t y).trans (one_smul G y).symm
    rw [z,orderOf_one] at h
    omega
  obtain ⟨y,e⟩ := u
  have k : orbit (zpowers g) y ⊆ orbit G y := by
    rintro _ ⟨a,rfl⟩
    exact ⟨a.val,rfl⟩
  have n : y ∉ Fix (zpowers g) X := fun x => e (x ⟨g,mem_zpowers g⟩)
  have t := Set.ncard_le_ncard k
  rw [←Nat.card_coe_set_eq (orbit (zpowers g) y),
    free_orbit ((Nat.card_zpowers _).trans h) n] at t
  by_cases a : ∀ x, x ∈ orbit G y
  · left
    constructor
    intro x z
    obtain ⟨p,rfl⟩ := a x
    obtain ⟨q,rfl⟩ := a z
    exact ⟨q*p⁻¹,by rw [mul_smul,inv_smul_smul]⟩
  push Not at a
  obtain ⟨x,d⟩ := a
  refine Or.inr ⟨x,fun v => ?_⟩
  have f := Set.ncard_add_ncard_compl (orbit G y)
  have l : v.val • x ∈ (orbit G y)ᶜ := by
    rintro ⟨g,w⟩
    exact d ⟨v.val⁻¹*g,by dsimp at w ⊢; rw [mul_smul,w,inv_smul_smul]⟩
  exact (Set.ncard_le_one (Set.toFinite _)).mp (by omega :
    (orbit G y)ᶜ.ncard ≤ 1) _ l _ d

variable [Finite G]

theorem lonely (s : Nat.card X ≤ 24) {K : Subgroup G} (b : 23 ∣ Nat.card K) :
    (Fix K X).ncard ≤ 1 := by
  obtain ⟨g,h⟩ := exists_prime_orderOf_dvd_card' (G := K) 23 b
  have c : Nat.card (zpowers g.val) = 23 :=
    (Nat.card_zpowers _).trans ((Subgroup.orderOf_coe g).trans h)
  obtain ⟨k,p,e,_⟩ := divisor X c
  have t : Fix K X ⊆ Fix (zpowers g.val) X := fun _ m =>
    fixed_iff.mpr ((zpowers_le.mpr g.property).trans (fixed_iff.mp m))
  rw [Nat.card_coe_set_eq] at e
  exact (Set.ncard_le_ncard t).trans (by omega)

end QIso.Supplement.Witt
