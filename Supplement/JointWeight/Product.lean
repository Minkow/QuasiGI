import Supplement.JointWeight.Orbit

/-!
# Average over the actual point orbits

The main estimate takes the largest possible kernel orbit.
The intermediate inequality retains the saving from a uniform
bound on smaller kernel orbits.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.JointWeight
open Factors Diagonal Overlap Subgroup Equiv Finset Primitive
universe u

universe v w t
open Axes
variable {I : Type u} {T : I → Type v} [∀ i, Group (T i)] {G : Type w} [Group G]
  {α : Type t} (ρ : G →* Perm α) (π : G →* (∀ i, T i))
variable [∀ i, IsSimpleGroup (T i)] [∀ i, Finite (T i)] [Fintype I] [LinearOrder I]
  [Finite G] [IsSolvable π.ker] [Fintype α] [Nonempty α] {c : ℝ}

def orbitCost (c : ℝ) (x : α) : ℝ :=
  2 * lg (fixed ρ x).index +
    (c-2) * lg (Nat.card ↥((partition ρ π).Fibre (cell ρ π x)))

omit [Nonempty α] in
/-- The second term vanishes on every singleton kernel orbit. -/
theorem average (P : Table α) (faithful : Function.Injective ρ)
    (acts : ∀ a, P.Iso P (ρ a)) (onto : Function.Surjective π)
    (linear : LinearEstimate.{u,v,t} T c) (hc : 0 ≤ c)
    (nonab : ∀ i, Nonabelian (T i)) :
    (Fintype.card α : ℝ) * ∑ i, lg (leastIndex (T i)) ≤
      2 * ∑ x : α, orbitCost ρ π c x := by
  obtain ⟨g,det⟩ := Axes.choose π onto nonab
  let moves (i : I) := univ.filter fun x : α => ρ (g i) x ≠ x
  have support (i : I) : ∃ x, ∀ y ∉ moves i, P.mul x y ∈ moves i := by
    have moved : ∃ x, ρ (g i) x ≠ x := by
      by_contra! fixed
      have h : g i = 1 := faithful (by rw [map_one]; exact Perm.ext fixed)
      exact (det i).2.1 (by rw [h,map_one])
    obtain ⟨x,hx⟩ := moved
    refine ⟨x,fun y hy => ?_⟩
    have ey : ρ (g i) y = y := by simpa [moves] using hy
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun e => hx ?_⟩
    rw [acts,ey] at e
    exact (P.right y).injective e
  have nn (i : I) : 0 ≤ lg (leastIndex (T i)) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (leastIndex_pos (T i)))
  apply (P.support_sum moves _ nn support).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum fun x _ => ?_
  simpa only [indexSum,sum_filter,moves,mem_filter,mem_univ,true_and,lg,orbitCost] using
    point ρ π onto linear hc nonab g det x

theorem productBound (P : Table α) (faithful : Function.Injective ρ)
    (acts : ∀ a, P.Iso P (ρ a)) (onto : Function.Surjective π)
    (linear : LinearEstimate.{u,v,t} T c) (hc : 2 ≤ c)
    (nonab : ∀ i, Nonabelian (T i)) {m : ℕ}
    (cap : ∀ x : α, Nat.card ↥((partition ρ π).Fibre (cell ρ π x)) ≤ m) :
    ∑ i, lg (leastIndex (T i)) ≤ 2 * (2 * lg (Fintype.card α) + (c-2) * lg m) := by
  have h := average ρ π P faithful acts onto linear (by linarith) nonab
  have s (x : α) : orbitCost ρ π c x ≤ 2 * lg (Fintype.card α) + (c-2) * lg m := by
    haveI : Nonempty ↥((partition ρ π).Fibre (cell ρ π x)) := ⟨⟨x,rfl⟩⟩
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      (mul_le_mul_of_nonneg_left (monotone Nat.card_pos (cap x)) (by linarith))
    rw [←Nat.card_eq_fintype_card]
    exact monotone (Nat.pos_of_ne_zero (fixed ρ x).index_ne_zero_of_finite) (fixed_index ρ x)
  have t := sum_le_sum (s := univ) fun x _ => s x
  rw [sum_const,card_univ,nsmul_eq_mul] at t
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card α)
  exact h.trans ((mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring))

theorem product (P : Table α) (faithful : Function.Injective ρ)
    (acts : ∀ a, P.Iso P (ρ a)) (onto : Function.Surjective π)
    (linear : LinearEstimate.{u,v,t} T c) (hc : 2 ≤ c)
    (nonab : ∀ i, Nonabelian (T i)) :
    ∑ i, lg (leastIndex (T i)) ≤ 2 * c * lg (Fintype.card α) := by
  have size (x : α) : Nat.card ↥((partition ρ π).Fibre (cell ρ π x)) ≤ Fintype.card α := by
    rw [←Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  exact (productBound ρ π P faithful acts onto linear hc nonab size).trans_eq (by ring)

end QIso.Supplement.JointWeight
