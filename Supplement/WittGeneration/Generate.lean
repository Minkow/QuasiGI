import Supplement.WittGeneration.Long

/-!
# Two generators of coprime orders

A cycle of order twenty-three fixes at most one letter. Choose
a conjugate of an element of order seven moving that letter if
it exists.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

namespace Action
variable (D : Action G X)
include D
variable [Finite G] [Finite X] [FaithfulSMul G X]

theorem proper {K : Subgroup G} (a : 7 ∣ Nat.card K) (b : 23 ∣ Nat.card K)
    (m : K ≠ ⊤) : (Fix K X).Nonempty := by
  rcases long_orbit (G := K) D.size.2 b with h|⟨x,e⟩
  · exact (m (D.full a b)).elim
  exact ⟨x,fun g => e ⟨g,mem_top _⟩⟩

theorem moving_seven (x : X) : ∃ b : G, orderOf b = 7 ∧ b • x ≠ x := by
  obtain ⟨g,h⟩ := exists_prime_orderOf_dvd_card' (G := G) 7 ((by decide : 7 ∣ 10200960).trans D.lower)
  have a : ∃ y : X, g • y ≠ y := by
    by_contra! q
    have z : g = 1 := eq_of_smul_eq_smul fun y : X => (q y).trans (one_smul G y).symm
    rw [z,orderOf_one] at h
    omega
  obtain ⟨y,m⟩ := a
  letI := D.transitive
  obtain ⟨t,rfl⟩ := exists_smul_eq G y x
  refine ⟨MulAut.conj t g,(orderOf_injective (MulAut.conj t).toMonoidHom (MulAut.conj t).injective g).trans h,?_⟩
  rw [MulAut.conj_apply,mul_smul,inv_smul_smul,mul_smul]
  exact (MulAction.injective t).ne m

theorem generating :
    ∃ a b : G, orderOf a = 23 ∧ orderOf b = 7 ∧ closure {a,b} = ⊤ := by
  obtain ⟨a,h⟩ := exists_prime_orderOf_dvd_card' (G := G) 23
    ((by decide : 23 ∣ 10200960).trans D.lower)
  have z := (Nat.card_zpowers a).trans h
  obtain ⟨x,v⟩ : ∃ x : X, ∀ y ∈ Fix (zpowers a) X, y = x := by
    by_cases t : (Fix (zpowers a) X).Nonempty
    · obtain ⟨x,k⟩ := t
      have l := lonely D.size.2 (dvd_of_eq z.symm)
      exact ⟨x,fun y e => (Set.ncard_le_one (Set.toFinite _)).mp l y e x k⟩
    obtain ⟨x⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card X by have := D.size; omega)).1
    exact ⟨x,fun y e => (t ⟨y,e⟩).elim⟩
  obtain ⟨b,w,n⟩ := D.moving_seven x
  refine ⟨a,b,h,w,?_⟩
  let K := closure ({a,b} : Set G)
  have l : a ∈ K := subset_closure (Or.inl rfl)
  have r : b ∈ K := subset_closure (Or.inr rfl)
  have s := K.orderOf_dvd_natCard l
  have t := K.orderOf_dvd_natCard r
  rw [h] at s
  rw [w] at t
  by_contra d
  obtain ⟨y,e⟩ := D.proper t s d
  have j := fixed_iff.mpr ((zpowers_le.mpr l).trans (fixed_iff.mp e))
  exact n (by rw [←v y j]; exact e ⟨b,r⟩)

end Action

end QIso.Supplement.Witt
