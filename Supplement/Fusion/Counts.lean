import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Ring

/-!
# Fixed point counts and the sum of the stabilizer orders

Suppose all nonidentity elements move m points and fix k points.
The excess of the sum over the constant contribution of k is m,
also after restriction to any subgroup.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Fusion
open Subgroup MulAction
universe v w
variable {G U : Type v} [Group G] [Group U] {X : Type w}

variable [MulAction G X] {k m : ℕ}

def Counts (G : Type v) [Group G] (X : Type w) [MulAction G X] (k m : ℕ) : Prop :=
  ∀ g : G, Nat.card (fixedBy X g) = k + if g = 1 then m else 0

private theorem indicator {Y : Type*} [Fintype Y] (p : Y → Prop) :
      Nat.card {y // p y} = ∑ y : Y, if p y then 1 else 0 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,←Finset.sum_filter,
      Finset.sum_const,smul_eq_mul,mul_one]

theorem Counts.sum (a : Counts G X k m) [Finite G] [Fintype X] :
    ∑ x : X, Nat.card (stabilizer G x) = Nat.card G * k + m := by
  letI := Fintype.ofFinite G
  calc
    _ = ∑ x : X, ∑ g : G, if g • x = x then 1 else 0 := by
      exact Finset.sum_congr rfl (fun x _ => indicator (fun g : G => g • x = x))
    _ = ∑ g : G, Nat.card (fixedBy X g) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun g _ => (indicator (fun x : X => g • x = x)).symm)
    _ = _ := by
      simp only [a _,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
        smul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,Nat.card_eq_fintype_card (α := G)]

theorem Counts.subgroup (a : Counts G X k m) (H : Subgroup G) : Counts H X k m := by
  intro h
  change Nat.card (fixedBy X h.val) = _
  rw [a]
  have e : h.val = 1 ↔ h = 1 := ⟨fun b => Subtype.ext b,by rintro rfl; rfl⟩
  by_cases n : h = 1
  · rw [if_pos (e.mpr n),if_pos n]
  rw [if_neg (mt e.mp n),if_neg n]

theorem counts [Finite X] (u : G) (h : ∀ g : G, g ≠ 1 → ∃ e : X ≃ X,
    ∀ y : X, e (u • y) = g • e y) :
    ∃ k m : ℕ, k + m = Nat.card X ∧ Counts G X k m := by
  let k := Nat.card (fixedBy X u)
  have b : k ≤ Nat.card X := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  refine ⟨k,Nat.card X - k,Nat.add_sub_of_le b,?_⟩
  intro g
  by_cases e : g = 1
  · have all : fixedBy X (1 : G) = ⊤ := Set.ext fun _ => by
      rw [mem_fixedBy,one_smul]
      exact iff_of_true rfl trivial
    rw [if_pos e,Nat.add_sub_of_le b,e,all]
    simp
  rw [if_neg e,add_zero]
  obtain ⟨s,t⟩ := h g e
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv s ?_)
  intro y
  change u • y = y ↔ g • s y = s y
  rw [←t,s.injective.eq_iff]

end QIso.Supplement.Fusion
