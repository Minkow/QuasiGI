import Supplement.SmallWitt.Generation

/-!
# Recovering the point stabilizers

The orbit of the letter fixed by a subgroup of order five has size
one or six. In the latter case the other five letters give a forbidden
index-five subgroup of the original stabilizer.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

section
variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

namespace Eleven
variable (D : Eleven G X) [Finite X]
include D
variable [Finite G] [FaithfulSMul G X]

theorem recognized : Recognized G X := by
  intro α x
  letI := D.transitive
  let K := α • stabilizer G x
  have e : Nat.card K = 720 := (aut_card _ _).trans (D.point_order x)
  obtain ⟨g,h⟩ := exists_prime_orderOf_dvd_card' (G := K) 5 (by rw [e]; decide)
  have a := (Nat.card_zpowers g).trans h
  have f : Nat.card (Fix (zpowers g) X) = 1 := by
    rw [fix_image]; exact D.single ((card_map_of_injective K.subtype_injective).trans a)
  obtain ⟨o,y,t⟩ := Nat.card_eq_one_iff_unique.mp f
  have unique (z : X) (m : z ∈ Fix (zpowers g) X) : z = y :=
    congrArg Subtype.val (o.elim (⟨z,m⟩ : Fix (zpowers g) X) ⟨y,t⟩)
  obtain ⟨i,j,k,n⟩ := orbit_mod y a
  have r := n t
  have d := dvd_of_mul_right_eq _ (orbit_order K y)
  have z : Nat.card (orbit K y) ≠ 11 := fun u =>
    (by decide : ¬11 ∣ 720) (by rwa [←u,←e])
  have c := Set.ncard_add_ncard_compl (orbit K y)
  rw [D.size,←Nat.card_coe_set_eq (orbit K y)] at c
  unfold Nat.ModEq at k
  have one : Nat.card (orbit K y) = 1 := by
    by_contra m
    obtain ⟨B,hB⟩ := prime_complement a y
      (fun z v => (unique z v).symm ▸ mem_orbit_self y) (by omega)
    let β : stabilizer G x ≃* K := α.subgroupMap (stabilizer G x)
    exact no_stabilizer_index D.three x (p := 5) (by rw [D.size]; decide)
      (by rw [D.point_order]; decide) (by rw [D.size]; decide)
      (by rw [D.point_order]; decide) (B.comap β.toMonoidHom)
      ((B.index_comap_of_surjective β.surjective).trans hB)
  have u := orbit_single one
  exact ⟨y,fun a => u ⟨a,mem_top _⟩,fun z m => unique z fun g => m g.val⟩

end Eleven

end

/-!
## Bounds for the eleven-letter action

Recovering the letters embeds the full automorphism group in the
symmetric group, with the same cycles for inner automorphisms.
-/
section
variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

namespace Eleven
variable (D : Eleven G X) [Finite X]
include D
variable [Finite G] [FaithfulSMul G X]
open Primitive Factors

theorem aut_dvd : Nat.card (MulAut G) ∣ 2 * Nat.card G := by
  let P : Sylow 11 G := Classical.choice inferInstance
  apply sylow_bound P
  rw [fifty_five (by rw [D.size]; decide : Nat.card X ≤ 12) (by rw [D.order]; decide)]
  letI := MulAction.compHom X D.recognized.letters
  haveI : FaithfulSMul (MulAut G) X := ⟨fun {_ _} h => D.recognized.injective (Equiv.ext h)⟩
  exact normalizer_eleven (by rw [D.size]; decide : Nat.card X ≤ 12)
    ((card_map_of_injective D.recognized.conj_injective).trans
      (once P (by rw [D.order]; decide) (by rw [D.order]; decide)))

theorem outer : IsSolvable (Out G) := D.recognized.soluble D.aut_dvd

theorem automorphisms : Nat.card (MulAut G) ≤ 2^21 := by
  apply (Nat.le_of_dvd (by rw [D.order]; decide) D.aut_dvd).trans
  rw [D.order]; decide

theorem test [Nontrivial G] : Threshold.Test G :=
  small_test D.automorphisms

theorem component [IsSimpleGroup G] (na : Diagonal.Nonabelian G)
    (J : Subgroup (MulAut G)) (h : ContainsInner J)
    (B : Subgroup J) (miss : ¬ (Primitive.inside h).range ≤ B) :
    ComponentCost (Nat.card (J ⧸ B)) (bits J) :=
  small_component D.automorphisms na J h B miss

end Eleven

end

end QIso.Supplement.Witt
