import Supplement.PlaneDesign.Involution

/-!
# The support of a commuting involution

When a subgroup of prime order has at most one fixed letter,
a commuting involution moves whole regular prime orbits.
Parity makes its nonempty support at least four primes long.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X] [Finite X]
variable {p : ℕ} [Fact p.Prime] {H : Subgroup G} {a : G}

theorem fixes_singleton (u : Nat.card (Fix H X) ≤ 1) (n : a ∈ H.normalizer) :
    Fix H X ⊆ Function.fixedPoints (toPermHom G X a) := by
  rw [Nat.card_coe_set_eq] at u
  exact fun _ k => (Set.ncard_le_one (Set.toFinite _)).mp u _ (keeps k n) _ k

theorem no_centralizer [Finite G] [FaithfulSMul G X] (v : EvenAction G X)
    (s : Nat.card X < 4*p) (l : 5 ≤ p)
    (c : Nat.card H = p) (u : Nat.card (Fix H X) ≤ 1)
    (h : orderOf a = 2) (n : a ∈ H.normalizer)
    (g : G) (w : g ∈ H) (b : Commute a g) : g = 1 := by
  by_contra e
  have k := H.orderOf_dvd_natCard w
  rw [c] at k
  have r := ((Fact.out : p.Prime).eq_one_or_self_of_dvd _ k).resolve_left
    (mt orderOf_eq_one_iff.mp e)
  have m : zpowers g = H := Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr w)
    (by rw [Nat.card_zpowers,r,c])
  let A := Function.fixedPoints (toPermHom G X a)
  have j : p ∣ Aᶜ.ncard := by
    apply stable_dvd r
    · intro x t o
      have i : a • (g • x) = g • x := o
      rw [smul_smul,b.eq,mul_smul] at i
      exact t ((MulAction.injective g) i)
    intro x t o
    exact t (fixes_singleton u n (by rw [←m,fixed_generator]; exact o))
  have y := Set.ncard_add_ncard_compl A
  have z : A.ncard ≡ Nat.card X [MOD 4] := by rw [←Nat.card_coe_set_eq]; exact v a h
  unfold Nat.ModEq at z
  have x : 4 ∣ Aᶜ.ncard := by omega
  have cop : Nat.Coprime 4 p :=
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (by decide : 0 < 4) (by omega : 4 < p))).symm
  have t := cop.mul_dvd_of_dvd_of_dvd x j
  have d : 0 < Aᶜ.ncard := by
    apply (Set.ncard_pos (Set.toFinite _)).mpr
    by_contra f
    have i : a = 1 := by
      apply eq_of_smul_eq_smul (α := X)
      intro q
      rw [one_smul]
      exact show q ∈ A from by_contra fun b => f ⟨q,b⟩
    rw [i,orderOf_one] at h
    omega
  have o := Nat.le_of_dvd d t
  omega

end QIso.Supplement.Witt
