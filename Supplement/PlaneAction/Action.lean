import Supplement.WittDegree.Bounds
import Supplement.LongCycle.Design

/-!
# A triply transitive action of degree twenty-two

The three-point stabilizer has order 48. The fixed sets of
subgroups of orders five, seven and eleven then have sizes
two, one and zero respectively.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

scoped instance fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩

structure Plane (G : Type v) (X : Type u) [Group G] [MulAction G X] : Prop where
  size : Nat.card X = 22
  order : Nat.card G = 443520
  three : IsMultiplyPretransitive G X 3

theorem fixed_of_triples [Finite X] {m : ℕ} (s : Nat.card X = 22) (e : 2 ∣ m)
    (f : ∀ U : Set X, U.ncard = 3 → Nat.card (fixingSubgroup G U) ∣ m)
    {p : ℕ} [Fact p.Prime] {H : Subgroup G}
    (h : Nat.card H = p) (l : ¬p ∣ m) :
    Nat.card (Fix H X) = 22 % p := by
  have k : Nat.card (Fix H X) < 3 := by
    by_contra! e
    rw [Nat.card_coe_set_eq] at e
    obtain ⟨U,m,d⟩ := Set.exists_subset_card_eq e
    have v : H ≤ fixingSubgroup G U := fun g u x => (m x.property) ⟨g,u⟩
    have a := card_dvd_of_le v
    rw [h] at a
    exact l (a.trans (f U d))
  have v := (IsPGroup.of_card (p := p) (n := 1) (by rw [pow_one]; exact h)).card_modEq_card_fixedPoints X
  have b : 3 ≤ p := by
    have j := (Fact.out : p.Prime).two_le
    by_contra! u
    exact l (by rw [show p = 2 by omega]; exact e)
  change Nat.card X % p = Nat.card (Fix H X) % p at v
  rw [s,Nat.mod_eq_of_lt (k.trans_le b)] at v
  exact v.symm

namespace Plane
variable (D : Plane G X)
include D
variable [Finite X]

theorem transitive : IsPretransitive G X := by
  letI := D.three
  letI : IsMultiplyPretransitive G X 2 :=
    isMultiplyPretransitive_of_le (n := 3) (by decide) (by rw [D.size]; decide)
  exact isPretransitive_of_is_two_pretransitive

theorem point_order (x : X) : Nat.card (stabilizer G x) = 20160 := by
  letI := D.transitive
  have h := (stabilizer G x).index_mul_card
  rw [index_stabilizer_of_transitive,D.size,D.order] at h
  omega

theorem fixing {U : Set X} (t : U.ncard = 3) :
    Nat.card (fixingSubgroup G U) = 48 := by
  have d := D.three.index_of_fixingSubgroup_mul t
  rw [D.size] at d
  have b : (fixingSubgroup G U).index = 9240 :=
    Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos 19) (d.trans (by decide))
  have h := (fixingSubgroup G U).index_mul_card
  rw [D.order,b] at h
  omega

theorem fixed {p : ℕ} [Fact p.Prime] {H : Subgroup G}
    (h : Nat.card H = p) (l : ¬p ∣ 48) :
    Nat.card (Fix H X) = 22 % p :=
  fixed_of_triples D.size (by decide) (fun _ d => dvd_of_eq (D.fixing d)) h l

end Plane

end QIso.Supplement.Witt
