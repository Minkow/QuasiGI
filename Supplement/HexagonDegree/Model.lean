import Supplement.HexagonDegree.Power
import Supplement.RootSimple.Core
import Supplement.FiveDegree.Cost
import Supplement.Primitive.Compatibility

/-!
# The permutation estimate on the rank-two presentations

Only this estimate needs the extra root coordinates. The
other three reductions use the positive subgroup or just
the pinning.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open Equiv Multiplicative
universe w

open Primitive Factors

def RootModel (G : Type v) [Group G] : Prop :=
  ∃ (K F : Type v) (_ : Field K) (_ : Field F) (_ : Algebra F K) (_ : Finite K) (_ : Finite F)
    (L : Edge F K) (C : Coroots L G), 2 < Nat.card K ∧ Nonempty (Gallery C) ∧ RootData K F G

theorem RootModel.covered (h : RootModel G) : Covered G := by
  obtain ⟨K,F,k,f,u,m,n,L,C,s,d,_⟩ := h
  exact ⟨K,F,k,f,u,m,n,L,C,s,d⟩

theorem RootModel.estimate [Finite G] (h : RootModel G) (s : 2^26 < Nat.card (MulAut G))
    {X : Type w} [Finite X] (ρ : G →* Perm X) (i : Function.Injective ρ) :
    ∃ m : ℕ, 5 ≤ m ∧ 2^m ≤ Nat.card X ∧ Nat.card (MulAut G) ≤ Nat.card X^(m+1) := by
  obtain ⟨K,F,_,_,_,_,_,L,C,t,⟨D⟩,a⟩ := h
  exact D.powers ρ t a s i

theorem Covered.inner_faithful [Finite G] (r : Covered G)
    {J : Subgroup (MulAut G)} (h : ContainsInner J) : Function.Injective (inside h) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨D⟩⟩ := r
  intro x y m
  exact D.faithful_conjugation (congrArg Subtype.val m)

theorem RootModel.component [Finite G] (r : RootModel G)
    (J : Subgroup (MulAut G)) (h : ContainsInner J)
    {X : Type w} [Finite X] (ρ : J →* Perm X) (i : Function.Injective ρ)
    (s : 2^26 < Nat.card J) : ComponentCost (Nat.card X) (bits J) := by
  obtain ⟨m,y,d,e⟩ := r.estimate (s.trans_le J.card_le_card_group) (ρ.comp (inside h))
    (i.comp (r.covered.inner_faithful h))
  have u : 2^5 ≤ Nat.card X := (Nat.pow_le_pow_right (by decide : 0 < 2) y).trans d
  exact ⟨fun _ => FiveDegree.from_power d (J.card_le_card_group.trans e) Nat.card_pos,
    fun _ => False.elim (by omega)⟩

end QIso.Supplement.Hexagon
