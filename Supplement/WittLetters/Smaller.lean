import Supplement.WittLetters.Orbit

/-!
# The subgroup of index twenty-three fixes a point

The orbit of the unique point fixed by an eleven-subgroup
has size one modulo eleven and cannot have size twelve by
reduction modulo seven. Its order rules out the full orbit.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

namespace Action
variable (D : Action G X)
include D
variable [Finite G] [Finite X] [FaithfulSMul G X]
variable {K : Subgroup G}

omit [FaithfulSMul G X] in
theorem smaller (s : Nat.card X = 23) (e : Nat.card K = 443520) :
    ∃! x, x ∈ Fix K X := by
  obtain ⟨g,h⟩ := exists_prime_orderOf_dvd_card' (G := K) 11 (by rw [e]; decide)
  obtain ⟨u,v⟩ := exists_prime_orderOf_dvd_card' (G := K) 7 (by rw [e]; decide)
  have a := (Nat.card_zpowers g).trans h
  have b := (Nat.card_zpowers u).trans v
  have f := D.eleven ((card_map_of_injective K.subtype_injective).trans a)
  have l := D.seven ((card_map_of_injective K.subtype_injective).trans b)
  rw [←fix_image,s] at f l
  have m : Nat.card (Fix (zpowers g) X) = 1 := f
  obtain ⟨o,x,t⟩ := Nat.card_eq_one_iff_unique.mp m
  obtain ⟨i,j,k,n⟩ := orbit_mod x a
  obtain ⟨z,p,q,_⟩ := orbit_mod x b
  have w := n t
  have r := Nat.card_le_card_of_injective (fun y : orbit K x => y.val) Subtype.val_injective
  have d := dvd_of_mul_right_eq _ (orbit_order K x)
  have y : Nat.card (orbit K x) ≠ 23 := fun o =>
    (by decide : ¬23 ∣ 443520) (by rwa [←o,←e])
  unfold Nat.ModEq at k q
  have c := orbit_single (by omega : Nat.card (orbit K x) = 1)
  refine ⟨x,fun a => c ⟨a,mem_top _⟩,?_⟩
  intro y h
  have u : y ∈ Fix (zpowers g) X := fun a => h a.val
  exact congrArg Subtype.val (o.elim (⟨y,u⟩ : Fix (zpowers g) X) ⟨x,t⟩)

end Action

end QIso.Supplement.Witt
