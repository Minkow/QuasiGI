import Supplement.SimpleOrders.Bound
import Supplement.JointWeight.Restriction

/-!
# The charge of a soluble restriction

The normal subgroup and its generator test are unchanged.
The coefficient in front of the coordinate charge is now 16.
The term for the factor permutation is unchanged.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SimpleOrders
open Factors Diagonal Overlap Subgroup Equiv Finset Primitive
universe u

open JointWeight
variable {T : Type u} [Group T] [Finite T] [IsSimpleGroup T]

theorem small_or_outer (a : Residual.{u}) (na : Nonabelian T) (h : ¬ Direct T) :
    Bound T ∨ Nat.card (Out T) ≤ leastIndex T := by
  by_cases s : Supported T
  · exact Or.inr (s.2.resolve_left h)
  exact Or.inl (a T na (fun l p => h (.inl ⟨l,p⟩)) (fun p => h (.inr (.inl p))) s)

theorem Residual.automorphisms (a : Residual.{u}) : AutBound.{u} 16 := by
  intro J _ _ _ na
  suffices d : Nat.card (MulAut J) ≤ Nat.card J ^ 2 ∨ Bound J by
    rcases d with q|q
    · exact q.trans (Nat.pow_le_pow_right Nat.card_pos (by decide))
    have k := leastIndex_le (bot_ne_top (α := Subgroup J))
    rw [index_bot] at k
    exact q.trans (Nat.pow_le_pow_left k _)
  by_cases v : Direct J
  · exact Or.inl (v.square na)
  exact (small_or_outer a na v).symm.imp_left square_of_order

theorem Residual.restriction (a : Residual.{u})
    {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal] :
    ∃ J : Subgroup G, NormalGate.Restriction N J ∧
      Real.logb 2 J.index ≤ xi N * (16 + Real.logb 2 (2 + xi N)) := by
  simpa only [Nat.cast_ofNat] using JointWeight.by_order a.automorphisms N

theorem outer_cost (a : Residual.{u}) (na : Nonabelian T) (h : ¬ Direct T) :
    xi (Out T) ≤ 16 * lg (leastIndex T) := by
  have k : Nat.card (Out T) ≤ leastIndex T ^ 16 := by
    rcases small_or_outer a na h with m|m
    · exact (Nat.card_le_card_of_surjective _
        (QuotientGroup.mk'_surjective (inners T))).trans m
    exact m.trans (Nat.le_self_pow (by decide) _)
  have b := (xi_le_bits (Out T)).trans (monotone Nat.card_pos k)
  rw [lg_pow] at b
  norm_num at b
  exact b

end QIso.Supplement.SimpleOrders
