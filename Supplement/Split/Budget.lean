import Supplement.Split.Directions
import Supplement.Split.Diagram

/-!
# A permutation lower bound without structural order tables

The central commutator calculation alone gives the degree bound.
The stronger power comparison records exactly the order estimate
it can pay for.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

namespace LocalData
variable (D : LocalData P K G)

open Fusion
variable [Fintype I] [Finite K] [Finite G] {D} (C : D.roots.Cartan)
include C

theorem lower {z : Vector I} (e : P.Root z) (n : 3 ≤ (P.near z).card)
    {s : ℕ} (b : 2*s ≤ (P.near z).card) :
    Line G (Nat.card K^(s+1)) := by
  obtain ⟨U,i,h⟩ := directions C e n
  exact U.bound i (by rwa [Nat.card_eq_fintype_card,Fintype.card_coe]) h

theorem degree (S : Shape P) {X : Type*} [Finite X] (ρ : G →* Equiv.Perm X)
    (j : Function.Injective ρ) : Nat.card K ^ (2*Nat.card I-1) ≤ Nat.card X := by
  obtain ⟨i,_,a,_⟩ := P.select D.obtuse (S.branch D.obtuse)
  have r := (S.range D.obtuse).1
  have h := lower C (P.root i) (by omega) (s := 2*Nat.card I-2) (by omega)
  rw [show 2*Nat.card I-2+1 = 2*Nat.card I-1 by omega] at h
  exact h.degree ρ j

theorem power (S : Shape P) :
    Power G (Nat.card K ^ (3*P.positiveRoots.card + 3*Nat.card I)) := by
  obtain ⟨i,s,e,b,k,l,h,t⟩ := S.budget D.obtuse
  have r := lower C (P.root i) (by omega) b
  have m : 2 ≤ Nat.card K := Finite.one_lt_card
  have a := (Nat.pow_le_pow_left m e).trans (Nat.pow_le_pow_right Nat.card_pos h)
  exact power_of_field r Nat.card_pos k l a t le_rfl

end LocalData

end QIso.Supplement.SimplyLaced
