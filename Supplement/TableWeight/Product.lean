import Supplement.TableWeight.Point

/-!
# Average the two charges without a uniform mark assumption

A factor retained even once has at least three quarters of the
points marked. All other factors have at least half the points
marked, and every one of those marks is missing.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.TableWeight
open Equiv Finset Diagonal Overlap Overlap.Axes Primitive Factors
universe u
variable {k : ℝ}
variable {I : Type u} {T : I → Type u} [∀ i, Group (T i)] {G : Type u} [Group G]
    {α : Type u} [Fintype α] (ρ : G →* Perm α) (π : G →* (∀ i, T i))
    [LinearOrder I] [∀ i, IsSimpleGroup (T i)] [∀ i, Finite (T i)]

theorem average (P : Table α) (faithful : Function.Injective ρ)
    (acts : ∀ a, P.Iso P (ρ a)) (onto : Function.Surjective π)
    (i : I) (nonab : Nonabelian (T i)) :
    Fintype.card α * value (T i) ≤ ∑ x, cost ρ π x i := by
  let A := points ρ π i
  let p (x : α) := Contained ((fixed ρ x).map π) i
  have nn := value_nonneg (T i)
  have bound (k : ℝ) (len : (Fintype.card α : ℝ) ≤ A.card*k)
      (pay : ∀ x ∈ A, k*value (T i) ≤ cost ρ π x i) :
      Fintype.card α * value (T i) ≤ ∑ x, cost ρ π x i := by
    have eq : ∑ x, cost ρ π x i = ∑ x ∈ A, cost ρ π x i := by
      apply (sum_subset (subset_univ A) ?_).symm
      intro x _ hx
      exact if_neg hx
    rw [eq]
    have h := sum_le_sum pay
    rw [sum_const,nsmul_eq_mul,←mul_assoc] at h
    exact (mul_le_mul_of_nonneg_right len nn).trans h
  by_cases h : ∃ x ∈ A, p x
  · obtain ⟨x,hx,hp⟩ := h
    have m : 3 * (Fintype.card α : ℝ) ≤ 4 * A.card := by
      exact_mod_cast retained_axis ρ π P faithful acts i nonab x hx hp
    refine bound (4/3) (by linarith) ?_
    intro y hy
    rw [cost,if_pos hy]
    split
    · exact le_rfl
    linarith
  have m : (Fintype.card α : ℝ) ≤ 2 * A.card := by
    exact_mod_cast half_axis ρ π P faithful acts onto i nonab
  refine bound 2 (by linarith) ?_
  intro y hy
  have miss : ¬ p y := fun q => h ⟨y,hy,q⟩
  rw [cost,if_pos hy,if_neg miss]

/-- This charges an arbitrary surjective product map with soluble
kernel. No section of the quotient is assumed. -/
theorem product [Fintype I] [Finite G] [IsSolvable π.ker] [Nonempty α]
    (order : Priced weight.{u}) (jp : LinearPrice weight.{u} k) (P : Table α)
    (faithful : Function.Injective ρ) (acts : ∀ a, P.Iso P (ρ a))
    (onto : Function.Surjective π) (nonab : ∀ i, Nonabelian (T i)) :
    ∑ i, value (T i) ≤ (4/3*k) * lg (Fintype.card α) := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card α by positivity)
  rw [mul_sum]
  apply (sum_le_sum fun i _ => average ρ π P faithful acts onto i (nonab i)).trans
  rw [sum_comm]
  have h := sum_le_sum (s := univ) fun x _ => point ρ π order jp onto nonab x
  rwa [sum_const, card_univ, nsmul_eq_mul] at h

end QIso.Supplement.TableWeight
