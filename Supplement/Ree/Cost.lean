import Supplement.Ree.Image
import Supplement.FiveDegree.Cost
import Supplement.Primitive.Budget
import Supplement.Primitive.Compatibility
import Supplement.Index.Least
import Supplement.Threshold.Tests

/-!
# The two order estimates for the Ree models

The faithful action has at least 128 points, so the eighth
power estimate suffices for both bounds, even without an
order cutoff.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Ree
open Equiv Perm Subgroup Ovoid
universe v
variable {K : Type v} [Field K] [CharP K 3]
variable (S : Twist K)

open Primitive Factors
universe w
variable {G : Type v} [Group G] [Finite G] [IsSimpleGroup G]

theorem Image.test (s : Image G) : Threshold.Test G := by
  obtain ⟨X,_,ρ,i,e⟩ := Index.least G
  obtain ⟨m,b⟩ := s.estimate ρ i
  have t : Nat.card X ≤ Threshold.height (1 : G) :=
    e.le.trans ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨1,b.trans ?_⟩
  exact (Nat.pow_le_pow_left t 8).trans
    (Nat.pow_le_pow_right (lt_of_lt_of_le (by omega : 0 < Nat.card X) t) (by decide))

theorem Image.component {X : Type w} [Finite X] (s : Image G) (na : Diagonal.Nonabelian G)
    (J : Subgroup (MulAut G)) (h : ContainsInner J)
    (ρ : J →* Perm X) (i : Function.Injective ρ) :
    ComponentCost (Nat.card X) (bits J) := by
  obtain ⟨m,b⟩ := s.estimate (ρ.comp (Primitive.inside h)) (i.comp (inside_injective h na))
  exact ⟨fun _ => FiveDegree.from_power m (J.card_le_card_group.trans b) Nat.card_pos,
    fun _ => False.elim (by omega)⟩

end QIso.Supplement.Ree
