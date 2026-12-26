import Supplement.Simplicity.Image
import Supplement.Simplicity.Criterion
import Supplement.FullDegree.Visible
import Supplement.PolarIndex.Minimum

/-!
# Simplicity of the projective polar group in dimension at least nine

The proof uses the derived group of the full isometry group in
every characteristic, retaining a marked quadratic form where present.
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

variable [Finite K] [Finite V] (hi : 9 ≤ finrank K V)
include hi

theorem central_kernel {T : Type w} [Group T] (π : group O →* T) (onto : Function.Surjective π)
    (na : Diagonal.Nonabelian T) : π.ker ≤ Subgroup.center (group O) := by
  by_contra nc
  have d := (Isometry.perfect O hi).image π
  rw [Subgroup.map_top_of_surjective π onto] at d
  obtain ⟨P⟩ := PolarIndex.pair O (by omega)
  exact no_class_two d na
    (quotient_commutes hi π nc onto (FullDegree.singular_u P) (FullDegree.nz_u P))

theorem polar_simple (O : Model K V) : IsSimpleGroup (Projectivization (fullGroup O)) := by
  obtain ⟨P⟩ := PolarIndex.pair O (by omega)
  obtain ⟨g,m⟩ := FullDegree.visible P hi
  exact simple_of_kernel (Isometry.perfect O hi) ⟨g.val,m⟩
    (fun _ _ π onto na => central_kernel hi π onto na)

end QIso.Supplement.Simplicity
