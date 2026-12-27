import Supplement.PlaneAction.Primitive

/-!
# Recognition of the twenty-two letters

For an automorphic image of a point stabilizer, the orbit of the
unique letter fixed by an element of order seven has size one or
fifteen. In the latter case its complement is a seven-point orbit.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

theorem prime_complement [Finite X] {p : ℕ} [Fact p.Prime]
    {H : Subgroup G} (a : Nat.card H = p) (x : X) (s : Fix H X ⊆ orbit G x)
    (c : (orbit G x)ᶜ.ncard = p) : ∃ B : Subgroup G, B.index = p := by
  obtain ⟨y,h⟩ := (Set.ncard_pos (Set.toFinite _)).mp (c.symm ▸ (Fact.out : p.Prime).pos : 0 < (orbit G x)ᶜ.ncard)
  have u : orbit G y ⊆ (orbit G x)ᶜ := by
    intro z m n
    have b := (orbit_eq_iff.mpr m).symm.trans (orbit_eq_iff.mpr n)
    exact h (orbit_eq_iff.mp b)
  have v : orbit H y ⊆ orbit G y := by
    rintro _ ⟨g,rfl⟩
    exact ⟨g.val,rfl⟩
  refine ⟨stabilizer G y,?_⟩
  rw [Subgroup.index_eq_card,← Nat.card_congr (orbitEquivQuotientStabilizer G y),Nat.card_coe_set_eq]
  have b := Set.ncard_le_ncard v
  rw [←Nat.card_coe_set_eq (orbit H y),free_orbit a (fun e => h (s e))] at b
  exact le_antisymm ((Set.ncard_le_ncard u).trans_eq c) b


namespace Plane
variable (D : Plane G X)
include D
variable [Finite X]
variable [Finite G] [FaithfulSMul G X]

theorem recognized : Recognized G X := by
  intro α x
  let K := α • stabilizer G x
  have e : Nat.card K = 20160 := (aut_card _ _).trans (D.point_order x)
  obtain ⟨g,h⟩ := exists_prime_orderOf_dvd_card' (G := K) 7 (by rw [e]; decide)
  obtain ⟨u,v⟩ := exists_prime_orderOf_dvd_card' (G := K) 5 (by rw [e]; decide)
  have a := (Nat.card_zpowers g).trans h
  have b := (Nat.card_zpowers u).trans v
  have f : Nat.card (Fix (zpowers g) X) = 1 := by
    rw [fix_image]; exact D.fixed ((card_map_of_injective K.subtype_injective).trans a) (by decide)
  have l : Nat.card (Fix (zpowers u) X) = 2 := by
    rw [fix_image]; exact D.fixed ((card_map_of_injective K.subtype_injective).trans b) (by decide)
  obtain ⟨o,y,t⟩ := Nat.card_eq_one_iff_unique.mp f
  have unique (z : X) (m : z ∈ Fix (zpowers g) X) : z = y :=
    congrArg Subtype.val (o.elim (⟨z,m⟩ : Fix (zpowers g) X) ⟨y,t⟩)
  obtain ⟨i,j,k,n⟩ := orbit_mod y a
  obtain ⟨w,p,q,_⟩ := orbit_mod y b
  have r := n t
  have d := dvd_of_mul_right_eq _ (orbit_order K y)
  have z : Nat.card (orbit K y) ≠ 22 := fun u =>
    (by decide : ¬22 ∣ 20160) (by rwa [←u,←e])
  have c := Set.ncard_add_ncard_compl (orbit K y)
  rw [D.size,←Nat.card_coe_set_eq (orbit K y)] at c
  unfold Nat.ModEq at k q
  have eight : Nat.card (orbit K y) ≠ 8 := by
    intro E
    rw [E,Nat.mod_eq_of_lt (by omega : w < 5)] at q
    omega
  have one : Nat.card (orbit K y) = 1 := by
    by_contra m
    obtain ⟨B,hB⟩ := prime_complement a y
      (fun z v => (unique z v).symm ▸ mem_orbit_self y) (by omega)
    let β : stabilizer G x ≃* K := α.subgroupMap (stabilizer G x)
    exact D.no_seven x (B.comap β.toMonoidHom)
      ((B.index_comap_of_surjective β.surjective).trans hB)
  have u := orbit_single one
  exact ⟨y,fun a => u ⟨a,mem_top _⟩,fun z m => unique z fun g => m g.val⟩

end Plane

end QIso.Supplement.Witt
