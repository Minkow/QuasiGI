import Supplement.Simplicity.Generation

/-!
# Perfection by matching two displacement vectors

Modulo the second derived group each translation commutes with every
isometry. Matching the action on a displacement plane once more shows
that the images of all small generators are central.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Simplicity
open Module Submodule Subgroup Recognition Isometry PolarPair
open Polar hiding step
universe v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {g h : V ≃ₗ[K] V}

theorem generator_small (m : g ∈ generators O) : Small g := by
  obtain ⟨_,u,_,_,v,t,_,s⟩ := m
  refine ⟨v,u,fun z => ?_⟩
  rw [delta_apply,s,step,add_assoc z,add_sub_cancel_left,add_assoc,←add_smul]
  exact in_plane _ _ _ _

theorem member {a : fullGroup O} (h : a.val ∈ Recognition.Derived O) :
    a ∈ _root_.commutator (fullGroup O) := by
  apply (Subgroup.mem_map_iff_mem (f := (fullGroup O).subtype) (fullGroup O).subtype_injective).mp
  rw [Subgroup.map_subtype_commutator]
  exact h

variable [Finite K] [Finite V] (hi : 7 ≤ finrank K V)
include hi

theorem mixed (a b : fullGroup O) (m : b.val ∈ elementary O) :
    ⁅b,a⁆ ∈ ⁅_root_.commutator (fullGroup O),_root_.commutator (fullGroup O)⁆ := by
  let D := ⁅_root_.commutator (fullGroup O),_root_.commutator (fullGroup O)⁆
  let π := QuotientGroup.mk' D
  let H := (Subgroup.centralizer {π a}).comap π
  have e : elementary O ≤ H.map (fullGroup O).subtype := by
    apply (Subgroup.closure_le _).mpr
    intro t ht
    let r : fullGroup O := ⟨t,inside O ht.1⟩
    refine ⟨r,?_,rfl⟩
    change π r ∈ Subgroup.centralizer {π a}
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    apply (commute_mod D r a).mp
    obtain ⟨c,k,l⟩ := centralize hi r (generator_small ht) a
    rw [l]
    exact Subgroup.commutator_mem_commutator (member (a := r) ht.1)
      (member (a := c) (contained O k))
  have t : b ∈ H :=
    (Subgroup.mem_map_iff_mem (f := (fullGroup O).subtype) (fullGroup O).subtype_injective).mp (e m)
  exact (commute_mod D b a).mpr (Subgroup.mem_centralizer_singleton_iff.mp t)

end QIso.Supplement.Simplicity

namespace QIso.Supplement.Isometry
open Module Polar Separation
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V]

theorem perfect (O : Model K V) (high : 7 ≤ finrank K V) :
    Perfect (⊤ : Subgroup (⁅fullGroup O,fullGroup O⁆ : Subgroup _)) := by
  apply perfect_derived_subgroup
  apply perfect_derived (generates O)
  intro a m b _
  obtain ⟨r,h,e⟩ := Simplicity.centralize high a m b
  rw [e,←commutatorElement_inv]
  exact Subgroup.inv_mem _ (Simplicity.mixed high a r h)

end QIso.Supplement.Isometry
