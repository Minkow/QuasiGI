import Supplement.SmallWitt.Eleven
import Supplement.PlaneDesign.Free

/-!
# An eleven-cycle cannot normalize a nontrivial two-group

If present, start with its unique fixed point. The orbit
of this letter under the two-group is invariant, so has size
one or twelve. Only the first size is a power of two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

section
variable {G : Type v} [Group G] {X : Type u} [MulAction G X] [Finite X]
variable {a : G} {H : Subgroup G}

theorem singleton_at (s : Nat.card X ≤ 12) (p : orderOf a = 11)
    (u : Nat.card (Fix (zpowers a) X) ≤ 1) (n : a ∈ H.normalizer)
    (b : IsPGroup 2 H) {x : X} (v : x ∈ Fix (zpowers a) X) :
    x ∈ Fix H X := by
  have f : a • x = x := v ⟨a,mem_zpowers a⟩
  have d := stable_dvd p (orbit H x \ {x}) (by
    rintro _ ⟨⟨g,rfl⟩,e⟩
    refine ⟨⟨⟨_,(mem_normalizer_iff.mp n g.val).mp g.property⟩,?_⟩,?_⟩
    · change (a*g.val*a⁻¹) • x = a • (g.val • x)
      rw [mul_smul,inv_smul_eq_iff.mpr f.symm,mul_smul]
    intro j
    exact e (MulAction.injective a ((show a • (g • x) = x from j).trans f.symm)))
    (by
      rintro y ⟨_,t⟩ i
      rw [Nat.card_coe_set_eq] at u
      exact t ((Set.ncard_le_one (Set.toFinite _)).mp u y
        (by rw [fixed_generator]; exact i) x v))
  rw [Set.ncard_diff (Set.singleton_subset_iff.mpr (mem_orbit_self x)),
    Set.ncard_singleton,←Nat.card_coe_set_eq] at d
  have l := Nat.card_le_card_of_injective (fun y : orbit H x => y.val) Subtype.val_injective
  have r : 0 < Nat.card (orbit H x) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨x,mem_orbit_self x⟩⟩,inferInstance⟩
  obtain ⟨k,c⟩ := b.card_orbit x
  have j : Nat.card (orbit H x) ≠ 12 := by
    intro o
    have e : 3 ∣ 2^k := by rw [←c,o]; decide
    exact (by decide : ¬3 ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow e)
  have m := orbit_single (by omega : Nat.card (orbit H x) = 1)
  exact fun g => m ⟨g,mem_top _⟩

end

/-!
## Excluding an eleven-cycle from the binary normalizer

The fixed set of the two-group has the same parity as the
degree. It contains any fixed letter of the eleven-cycle.
It therefore meets the long orbit and contains all of it.
-/
section
variable {G : Type v} [Group G] {X : Type u} [MulAction G X] [Finite X] [Finite G] [FaithfulSMul G X]

theorem no_binary (s : Nat.card X ≤ 12) {H : Subgroup G}
    (b : IsPGroup 2 H) (m : 2 ∣ Nat.card H) : ¬11 ∣ Nat.card H.normalizer := by
  intro e
  obtain ⟨a,h⟩ := exists_prime_orderOf_dvd_card' (G := H.normalizer) 11 e
  have p := (Subgroup.orderOf_coe a).trans h
  have r := (Nat.card_zpowers _).trans p
  obtain ⟨k,q,t,_⟩ := divisor X r
  have l : Nat.card (Fix (zpowers a.val) X) ≤ 1 := by omega
  have f : Fix (zpowers a.val) X ⊆ Fix H X := fun _ j => singleton_at s p l a.property b j
  have y := b.card_modEq_card_fixedPoints X
  change Nat.card X ≡ Nat.card (Fix H X) [MOD 2] at y
  unfold Nat.ModEq at y
  have n : ¬ Fix H X ⊆ Fix (zpowers a.val) X := by
    intro j
    rw [Set.Subset.antisymm j f] at y
    omega
  obtain ⟨x,v,w⟩ := Set.not_subset.mp n
  have d : orbit (zpowers a.val) x ⊆ Fix H X := by
    rintro _ ⟨g,rfl⟩
    exact keeps v ((zpowers_le.mpr a.property) g.property)
  have i := Set.ncard_le_ncard d
  rw [←Nat.card_coe_set_eq,←Nat.card_coe_set_eq,free_orbit r w] at i
  have z : Fix H X = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [Set.ncard_univ,←Nat.card_coe_set_eq]
    omega
  have o : H = ⊥ := by
    refine bot_unique (fun g u => mem_bot.mpr (eq_of_smul_eq_smul (fun x : X => ?_)))
    rw [one_smul]
    exact (show x ∈ Fix H X by rw [z]; trivial) ⟨g,u⟩
  rw [o,card_bot] at m
  omega

end

/-!
## Retention of the long-cycle normalizer

In degrees eleven and twelve the permutation normalizer has
order 110. The Sylow congruence fixes the ambient order at 55.
Transfer and the two-group obstruction retain this normalizer
in every even-order subgroup containing the long cycle.
-/
section
variable {G : Type v} [Group G] {X : Type u} [MulAction G X] [Finite X] [Finite G] [FaithfulSMul G X]

theorem normalizer_eleven (s : Nat.card X ≤ 12) {H : Subgroup G}
    (a : Nat.card H = 11) : Nat.card H.normalizer ∣ 110 :=
  long_normalizer (toPermHom G X) (faithful_action G X) s a

theorem fifty_five (s : Nat.card X ≤ 12) (q : Nat.card G ≡ 55 [MOD 121])
    (P : Sylow 11 G) : Nat.card P.toSubgroup.normalizer = 55 := by
  have a := once P (by unfold Nat.ModEq at q; omega) (by unfold Nat.ModEq at q; omega)
  have f := card_dvd_of_le P.toSubgroup.le_normalizer
  rw [a] at f
  exact order_eleven (u := 1) (by decide) (by decide) f
    ((normalizer_eleven s a).trans (by decide))
    (by rw [P.toSubgroup.normalizer.index_mul_card]; exact q) (residue P)

theorem retain_eleven (s : Nat.card X ≤ 12) (q : Nat.card G ≡ 55 [MOD 121])
    {K : Subgroup G} (w : 2 ∣ Nat.card K) (y : 11 ∣ Nat.card K) :
    55 ∣ Nat.card K ∧ K.index ≡ 1 [MOD 11] := by
  let P : Sylow 11 G := Classical.choice inferInstance
  let A : Sylow 11 K := Classical.choice inferInstance
  let B : Sylow 2 K := Classical.choice inferInstance
  obtain ⟨a,m⟩ := inherited A y (by unfold Nat.ModEq at q; omega) (fifty_five s q)
  have h := no_binary s B.isPGroup' (B.dvd_card_of_dvd_card w)
  exact matched_normalizer K P A (fifty_five s q P)
    (unchanged A B a h m (by decide : Nat.Prime 5))

end

end QIso.Supplement.Witt
