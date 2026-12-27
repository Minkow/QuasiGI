import Supplement.Suzuki.Image
import Supplement.FiveDegree.Cost
import Supplement.Primitive.Budget
import Supplement.Primitive.Compatibility
import Supplement.Index.Least
import Supplement.Threshold.Tests

/-!
# The two order estimates for the Suzuki models

The same degree bound applies to the least-index action and to
the restriction of any faithful action to the inner group. The
cutoff on the almost simple group implies a degree of at least 32,
since the field size is a power of two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Suzuki
open Equiv Perm Subgroup
universe v
variable {K : Type v} [Field K] [CharP K 2]
variable (S : Twist K)

open Primitive Factors
universe w
variable {G : Type v} [Group G]

theorem Image.test [Nontrivial G] (s : Image G) : Threshold.Test G := by
  letI := s.simple
  letI := s.finite
  obtain ⟨X,_,ρ,i,e⟩ := Index.least G
  obtain ⟨n,m,b⟩ := s.estimate ρ i
  rw [e] at m
  have t : 2^n ≤ Threshold.height (1 : G) :=
    m.trans ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨1,b.trans ?_⟩
  exact (Nat.pow_le_pow_left t 6).trans
    (Nat.pow_le_pow_right (lt_of_lt_of_le (by positivity) t) (by decide))

theorem Image.component {X : Type w} [Finite X] (s : Image G)
    (J : Subgroup (MulAut G)) (h : ContainsInner J)
    (ρ : J →* Perm X) (i : Function.Injective ρ) (j : 2^26 < Nat.card J) :
    ComponentCost (Nat.card X) (bits J) := by
  letI := s.simple
  letI := s.finite
  obtain ⟨n,m,b⟩ := s.estimate (ρ.comp (Primitive.inside h)) (i.comp (inside_injective h s.nonabelian))
  have r := J.card_le_card_group.trans b
  have k : 5 ≤ n := by
    by_contra! t
    have a := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ 4 by omega)
    exact j.not_ge (r.trans ((Nat.pow_le_pow_left a 6).trans (by decide)))
  have e : 2^5 ≤ Nat.card X := (Nat.pow_le_pow_right (by decide) k).trans m
  have d := r.trans (Nat.pow_le_pow_left m 6)
  exact ⟨fun _ => FiveDegree.from_power e d Nat.card_pos,fun _ => False.elim (by omega)⟩

end QIso.Supplement.Suzuki
