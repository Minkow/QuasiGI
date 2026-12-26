import Supplement.Recognition.Singular

/-!
# The derived group and singular extensions
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z a b c : V}

abbrev Derived (O : Model K V) := (⁅fullGroup O,fullGroup O⁆ : Subgroup (V ≃ₗ[K] V))

theorem inside (O : Model K V) : Derived O ≤ fullGroup O :=
  Subgroup.commutator_le.mpr fun _ a _ b =>
    (fullGroup O).mul_mem ((fullGroup O).mul_mem ((fullGroup O).mul_mem a b)
      ((fullGroup O).inv_mem a)) ((fullGroup O).inv_mem b)

theorem coords {z : V} (h : z ∈ plane K x y) : ∃ i j : K, i • x + j • y = z := by
  obtain ⟨s,l,t,r,e⟩ := Submodule.mem_sup.mp h
  obtain ⟨i,rfl⟩ := mem_span_singleton.mp l
  obtain ⟨j,rfl⟩ := mem_span_singleton.mp r
  exact ⟨i,j,e⟩

theorem perp_plane (h : O.B z x = 0) (k : O.B z y = 0) : z ∈ perp O.B (plane K x y) := by
  intro t m
  obtain ⟨i,j,rfl⟩ := coords m
  rw [O.B.add,O.B.scale,O.B.scale,h,k,mul_zero,mul_zero,zero_add]

structure Extends (O : Model K V) (U : Submodule K V) (z : V) : Prop where
  out : z ∉ U
  good : Singular O z
  orth : z ∈ perp O.B U

theorem Extends.nz {U : Submodule K V} (e : Extends O U z) : z ≠ 0 :=
  fun k => e.out (k.symm ▸ U.zero_mem)

end QIso.Supplement.Recognition
