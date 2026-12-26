import Supplement.Simplicity.Transport

/-!
# Translations generate the entire derived group

Modulo translations, small generators commute. Indeed a product of
translations can move a support plane into the perpendicular space
of the other support plane.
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

theorem normal_derived (f : fullGroup O) (m : g ∈ Recognition.Derived O) :
    f.val*g*f.val⁻¹ ∈ Recognition.Derived O := by
  change g ∈ ⁅fullGroup O,fullGroup O⁆ at m
  rw [←map_subtype_commutator] at m
  obtain ⟨t,k,rfl⟩ := mem_map.mp m
  change _ ∈ ⁅fullGroup O,fullGroup O⁆
  rw [←map_subtype_commutator]
  exact ⟨f*t*f⁻¹,Subgroup.Normal.conj_mem inferInstance _ k f,rfl⟩

theorem normal_elementary (O : Model K V) :
    ((elementary O).comap (fullGroup O).subtype).Normal where
  conj_mem g m f := by
    change f.val*g.val*f.val⁻¹ ∈ elementary O
    change g.val ∈ Subgroup.closure (generators O) at m
    let a := (MulAut.conj f.val).toMonoidHom
    have stable : Subgroup.closure (generators O) ≤ (elementary O).comap a := by
      apply (Subgroup.closure_le _).mpr
      rintro t ⟨d,x,n,s,u⟩
      have nz : f.val x ≠ 0 := (map_ne_zero_iff f.val f.val.injective).mpr n
      exact Subgroup.subset_closure (show f.val*t*f.val⁻¹ ∈ generators O from
        ⟨normal_derived f d,_,nz,s.image f.property,u.move f.property⟩)
    exact stable m

variable [Finite K] [Finite V] (hi : 9 ≤ finrank K V)
include hi

theorem disjoint (O : Model K V) (a : fullGroup O) (m : Small a.val) (b : fullGroup O)
    (n : Small b.val) :
    ∃ r : fullGroup O, r.val ∈ elementary O ∧ Commute (r*a*r⁻¹) b := by
  obtain ⟨u,v,s⟩ := m
  obtain ⟨x,y,t⟩ := n
  obtain ⟨f,h,p,q⟩ := relocate_two O hi (U := plane K x y)
    (by have := plane_size K x y; omega) u v
  obtain ⟨r,j,e,k⟩ := match_two hi f h u v
  let c : fullGroup O := ⟨r,inside O (contained O j)⟩
  have l := plane_image (g := a) s c (W := perp O.B (plane K x y))
    (show r u ∈ _ by rw [e]; exact p) (show r v ∈ _ by rw [k]; exact q)
  exact ⟨c,j,commute _ _ (fun z w => l z _ (t w))⟩

theorem generates (O : Model K V) : elementary O = Recognition.Derived O := by
  refine le_antisymm (contained O) ?_
  change ⁅fullGroup O,fullGroup O⁆ ≤ _
  rw [←map_subtype_commutator,Subgroup.map_le_iff_le_comap]
  let L := (elementary O).comap (fullGroup O).subtype
  letI : L.Normal := normal_elementary O
  apply commutator_from_generators (Isometry.generates O)
  intro a m b n
  obtain ⟨r,t,c⟩ := disjoint hi O a m b n
  let π := QuotientGroup.mk' L
  have z : π r = 1 := (QuotientGroup.eq_one_iff _).mpr t
  have e := c.map π
  rw [map_mul,map_mul,map_inv,z,one_mul,inv_one,mul_one] at e
  exact (commute_mod L _ _).mpr e

end QIso.Supplement.Simplicity
