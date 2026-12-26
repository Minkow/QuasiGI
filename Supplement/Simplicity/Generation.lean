import Supplement.Simplicity.Transport

/-!
# Translations generate the entire derived group

For any small generator a, a product of translations can agree
with a given isometry on the displacement plane of a. Their
difference centralizes a.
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

variable [Finite K] [Finite V] (hi : 7 ≤ finrank K V)
include hi

theorem centralize (a : fullGroup O) (m : Small a.val) (b : fullGroup O) :
    ∃ c : fullGroup O, c.val ∈ elementary O ∧ ⁅a,b⁆ = ⁅a,c⁆ := by
  obtain ⟨u,v,s⟩ := m
  obtain ⟨r,j,e,k⟩ := match_two hi b.val b.property u v
  let c : fullGroup O := ⟨r,inside O (contained O j)⟩
  let d := c⁻¹ * b
  have fixed (z : V) (l : z ∈ plane K u v) : d.val z = z := by
    apply (inverse_fixes c b z).mpr
    obtain ⟨x,mx,y,my,rfl⟩ := Submodule.mem_sup.mp l
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp mx
    obtain ⟨w,rfl⟩ := mem_span_singleton.mp my
    change b.val _ = r _
    rw [map_add,map_add,map_smul,map_smul,map_smul,map_smul,e,k]
  have t : Commute a d := by
    apply Isometry.commute
    intro x y
    exact O.B.flip_zero (Isometry.fixed d.property y _ (fixed _ (s x)))
  exact ⟨c,j,(show ⁅a,b⁆ = ⁅a,c*d⁆ by unfold d; rw [mul_inv_cancel_left]).trans
    (omit_left_factor a c d t.symm)⟩

theorem generates (O : Model K V) : elementary O = Recognition.Derived O := by
  refine le_antisymm (contained O) ?_
  change ⁅fullGroup O,fullGroup O⁆ ≤ _
  rw [←map_subtype_commutator,Subgroup.map_le_iff_le_comap]
  let L := (elementary O).comap (fullGroup O).subtype
  letI : L.Normal := normal_elementary O
  apply commutator_from_generators (Isometry.generates O)
  intro a m b _
  obtain ⟨r,t,e⟩ := centralize hi a m b
  rw [e]
  apply (commute_mod L _ _).mpr
  let π := QuotientGroup.mk' L
  have z : π r = 1 := (QuotientGroup.eq_one_iff _).mpr t
  change Commute (π a) (π r)
  rw [z]
  exact Commute.one_right _

end QIso.Supplement.Simplicity
