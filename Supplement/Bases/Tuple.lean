import Supplement.Index.Residual

/-!
# Bases for the residual almost simple coset actions

A base is a set with trivial pointwise stabilizer. The three bounds
distinguish the small-degree charge for two copies and the
transition from five to six at degree thirty-two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Bases
open Subgroup Primitive Factors Diagonal Overlap
universe u v
variable {G : Type u} [Group G] {T : Type v} [Group T] {n d : ℕ}

def HasBase (G : Type u) [Group G] (X : Type v) [MulAction G X] (n : ℕ) : Prop :=
  ∃ S : Set X, S.ncard ≤ n ∧ ∀ g : G, (∀ x ∈ S, g • x = x) → g = 1

def length (d : ℕ) := if d ≤ 24 then 7 else if d < 32 then 5 else 6

theorem length_le (d : ℕ) : length d ≤ 7 := by
  unfold length
  split_ifs <;> decide

variable [Finite G] {X : Type v} [Finite X] [Nonempty X] [MulAction G X]

omit [Finite G] in
theorem HasBase.order (h : HasBase G X n) : Nat.card G ≤ Nat.card X ^ n := by
  obtain ⟨S,k,v⟩ := h
  let f (g : G) : S → X := fun i => g • i.val
  have inj : Function.Injective f := by
    intro g y e
    apply inv_mul_eq_one.mp
    apply v
    intro x p
    have t : g • x = y • x := congrFun e ⟨x,p⟩
    rw [mul_smul,←t,inv_smul_smul]
  have t := Nat.card_le_card_of_injective f inj
  rw [Nat.card_fun,Nat.card_coe_set_eq] at t
  exact t.trans (Nat.pow_le_pow_right Nat.card_pos k)

theorem HasBase.log (h : HasBase G X n) : bits G ≤ (n : ℝ) * lg (Nat.card X) := by
  have u := monotone Nat.card_pos h.order
  rw [lg_pow] at u
  exact u

theorem HasBase.cost (h : HasBase G X (length (Nat.card X)))
    (f : Function.Injective (MulAction.toPermHom G X))
    (p : 2^26 < Nat.card G) : ComponentCost (Nat.card X) (bits G) := by
  have t : 11 ≤ Nat.card X := by
    by_contra! k
    have w := Nat.card_le_card_of_injective _ f
    rw [Nat.card_perm] at w
    exact p.not_ge (w.trans ((Nat.factorial_le (show Nat.card X ≤ 10 by omega)).trans
      (by decide : Nat.factorial 10 ≤ 2^26)))
  have m := h.log
  unfold length at m
  constructor
  · intro z
    rw [if_neg (by omega : ¬ (Nat.card X) ≤ 24)] at m
    unfold budget
    split at m
    · norm_num at m
      nlinarith [four_bits z]
    · have l := floor_bits (k := 5) (n := (Nat.card X)) (by omega)
      norm_num at m l
      nlinarith
  intro z
  rw [if_pos z] at m
  rw [budget,lg_pow]
  have y := floor_bits (k := 17) (n := (Nat.card X) ^ 5)
    ((by decide : 2^17 ≤ 11^5).trans (Nat.pow_le_pow_left t _))
  rw [lg_pow] at y
  norm_num at y m ⊢
  nlinarith [sq_nonneg (5 * lg (Nat.card X) - 17)]

end QIso.Supplement.Bases
