import Supplement.SmallWitt.Generation
import Supplement.SmallWitt.Order

/-!
# The twelve-letter action and its point stabilizers

The point stabilizer on the other eleven letters is sharply
four-transitive. Its order follows from orbit-stabilizer.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

section
variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

structure Twelve (G : Type v) (X : Type u) [Group G] [MulAction G X] : Prop where
  size : Nat.card X = 12
  order : Nat.card G = 95040
  five : IsMultiplyPretransitive G X 5

theorem PreservesLittle.twelve [Finite X] [Finite G] [FaithfulSMul G X]
    {S : Little X 1} (d : PreservesLittle G S)
    (v : EvenAction G X) (t : IsMultiplyPretransitive G X 5) : Twelve G X :=
  ⟨S.size,d.order v t (by decide) (by decide) (by decide),t⟩

namespace Twelve
variable (D : Twelve G X) [Finite X]
include D

theorem transitive : IsPretransitive G X := by
  letI := D.five
  letI : IsMultiplyPretransitive G X 2 :=
    isMultiplyPretransitive_of_le (n := 5) (by decide) (by rw [D.size]; decide)
  exact isPretransitive_of_is_two_pretransitive

theorem point_order (x : X) : Nat.card (stabilizer G x) = 7920 := by
  letI := D.transitive
  have h := (stabilizer G x).index_mul_card
  rw [index_stabilizer_of_transitive,D.size,D.order] at h
  omega

theorem derived (x : X) :
    Eleven (stabilizer G x) (SubMulAction.ofStabilizer G x) := by
  letI := D.transitive
  refine ⟨?_,D.point_order x,SubMulAction.ofStabilizer.isMultiplyPretransitive.mp D.five⟩
  rw [SubMulAction.nat_card_ofStabilizer_eq,D.size]

theorem five_fixed [Finite G] [FaithfulSMul G X]
    {H : Subgroup G} (a : Nat.card H = 5) : Nat.card (Fix H X) = 2 := by
  obtain ⟨k,l,t,_⟩ := divisor X a
  rw [D.size] at t
  have d : Nat.card (Fix H X) < 5 := by
    by_contra! e
    rw [Nat.card_coe_set_eq] at e
    obtain ⟨A,u,h⟩ := Set.exists_subset_card_eq e
    have m : H ≤ fixingSubgroup G A := fun g b x => u x.property ⟨g,b⟩
    have r := D.five.index_of_fixingSubgroup_mul h
    rw [D.size] at r
    have b : (fixingSubgroup G A).index = 95040 :=
      Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos 7) (r.trans (by decide))
    have j := (fixingSubgroup G A).index_mul_card
    rw [D.order,b] at j
    have w := Subgroup.card_le_of_le m
    omega
  omega

end Twelve

end

/-!
## A long cycle whose fixed letter is moved

The orbit of the fixed letter is one modulo eleven. Moving it
therefore makes the subgroup transitive.
-/
section
variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

namespace Twelve
variable (D : Twelve G X) [Finite X]
include D
variable [Finite G] [FaithfulSMul G X]

theorem moves {K : Subgroup G} {x : K} {z : X}
    (a : orderOf x = 11) (f : x • z = z) {y : K} (m : y • z ≠ z) :
    ∀ w : X, Nat.card (orbit K w) = 12 := by
  have c := (Nat.card_zpowers x).trans a
  obtain ⟨k,l,t,_⟩ := divisor X c
  rw [D.size] at t
  obtain ⟨i,h,e,u⟩ := orbit_mod z c
  have j := u (by rw [fixed_generator]; exact f)
  have b : Nat.card (orbit K z) ≠ 1 := fun v => m (orbit_single v ⟨y,mem_top _⟩)
  have s := Set.ncard_add_ncard_compl (orbit K z)
  rw [←Nat.card_coe_set_eq,D.size] at s
  unfold Nat.ModEq at e
  have q : Nat.card (orbit K z) = 12 := by omega
  have r := Set.eq_of_subset_of_ncard_le (Set.subset_univ (orbit K z))
    (by rw [Set.ncard_univ,←Nat.card_coe_set_eq,D.size,q])
  intro w
  rwa [orbit_eq_iff.mpr (show w ∈ orbit K z by rw [r]; trivial)]

end Twelve

theorem intersection_card (A B : Subgroup G) :
    Nat.card (A.subgroupOf B) = Nat.card (B.subgroupOf A) := by
  rw [←card_map_of_injective B.subtype_injective,subgroupOf_map_subtype,
    ←card_map_of_injective A.subtype_injective (K := B.subgroupOf A),subgroupOf_map_subtype,
    inf_comm]

end

/-!
## Two generators from two point stabilizers

Choose an element of order eight fixing one letter, then a cycle
of length eleven fixing a letter moved by the first element. The
first stabilizer in the generated group has order divisible by
both eight and eleven.
-/
section
variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

namespace Twelve
variable (D : Twelve G X) [Finite X]
include D
variable [Finite G] [FaithfulSMul G X]

theorem full {K : Subgroup G} (y : X) {b : G} (e : orderOf b = 8)
    (l : b • y = y) (m : b ∈ K) (p : 11 ∣ Nat.card K)
    (r : Nat.card (orbit K y) = 12) : K = ⊤ := by
  let H := stabilizer G y
  let B := K.subgroupOf H
  have k : Nat.card (stabilizer K y) = Nat.card B := intersection_card H K
  have j := orbit_order K y
  rw [r,k] at j
  have a : 11 ∣ Nat.card B := by
    rw [←j] at p
    exact ((by decide : Nat.Prime 11).dvd_or_dvd p).resolve_left (by decide)
  have u : 8 ∣ Nat.card B := by
    let c : H := ⟨b,l⟩
    rw [←((Subgroup.orderOf_coe c).symm.trans e)]
    exact B.orderOf_dvd_natCard (show c ∈ B from m)
  haveI := faithful_remainder G y
  have t : B = ⊤ := (D.derived y).order_eight_full a u
  apply eq_top_of_card_eq
  rw [←j,t,card_top,D.order,show Nat.card H = 7920 from D.point_order y]

theorem pair : ∃ x y : G, closure {x,y} = ⊤ := by
  obtain ⟨y⟩ := (Nat.card_pos_iff.mp (by rw [D.size]; decide : 0 < Nat.card X)).1
  haveI := faithful_remainder G y
  obtain ⟨b,h⟩ := (D.derived y).eight (D.derived y).signed
  have e := (Subgroup.orderOf_coe b).trans h
  have l : ∃ z : X, b.val • z ≠ z := by
    by_contra! t
    have u := eq_of_smul_eq_smul fun z : X => (t z).trans (one_smul G z).symm
    rw [u,orderOf_one] at e
    omega
  obtain ⟨z,m⟩ := l
  obtain ⟨a,w⟩ := exists_prime_orderOf_dvd_card' (G := stabilizer G z) 11
    (by rw [D.point_order]; decide)
  let K := closure ({a.val,b.val} : Set G)
  have v : b.val ∈ K := subset_closure (Or.inr rfl)
  let x : K := ⟨a.val,subset_closure (Or.inl rfl)⟩
  have q : orderOf x = 11 :=
    (Subgroup.orderOf_coe x).symm.trans ((Subgroup.orderOf_coe a).trans w)
  refine ⟨a.val,b.val,D.full y e (mem_stabilizer_iff.mp b.property) v ?_ ?_⟩
  · rw [←q]; exact orderOf_dvd_natCard x
  exact D.moves q (show x • z = z from mem_stabilizer_iff.mp a.property)
    (y := ⟨b.val,v⟩) m y

end Twelve

end

end QIso.Supplement.Witt
