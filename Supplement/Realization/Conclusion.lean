import Supplement.Realization.Extension
import Supplement.Realization.LinearCase
import Supplement.Recognition.Conclusion

/-!
# Realizing the projective automorphisms of a large row

The point action determines the required semilinear map. Only the
ordinary linear row needs an inverse-transpose generator. This proves
the exact generator statement used by the projective reduction.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Realization
open Module Submodule Polar Isometry Recognition
universe u v
variable {K V W : Type v} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
open Subgroup
variable [Finite K] [Finite V] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem polar_induces (low : 7 ≤ finrank K V) (O : Model K V)
    (β : MulAut (Projectivization (fullGroup O))) (e : Equiv.Perm (PolarPoint O))
    (m : Matches (polarAction (centralCover (Isometry.separated O low) β))
      (polarAction (centralCover (Isometry.separated O low) (MulEquiv.refl _))) e) :
    ∃ D : Coordinates K V K V, Induces (Recognition.Derived O).subtype D β := by
  have t := collinear low low m
  let f : JoinMap (polar O low) (polar O low) := ⟨e,polar_join low t⟩
  obtain ⟨D,h⟩ := polar_coordinates (f := f) t
  refine ⟨D,h.induces (polar_spans O low) _ β ?_⟩
  intro a b k x y l
  exact l.transport (h := polar_admits O) (k := polar_admits O) m a b k

variable (hi : 9 ≤ finrank K V)
include p hi

theorem polar_case (O : Model K V) (s : Family)
    (β : MulAut (Projectivization (fullGroup O))) : β ∈ matrixGenerators (fullGroup O) s := by
  letI := Implementer.finiteLinear K V
  let C := centralCover (Isometry.separated O (by omega)) β
  let E := centralCover (Isometry.separated O (by omega)) (MulEquiv.refl _)
  obtain ⟨e,m,_⟩ := polar_equivalence p hi hi C E
  exact Or.inl (polar_induces (by omega) O β e m)

theorem generators {J : Subgroup (V ≃ₗ[K] V)} {s : Family} (r : Row K V J s) :
    Subgroup.closure (matrixGenerators J s) = ⊤ := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : Nontrivial V := finrank_pos_iff.mp (show 0 < finrank K V by omega)
  apply top_unique
  intro β _
  rcases present r with ⟨rfl,rfl⟩|⟨O,rfl,rfl⟩
  · exact linear_case p (by omega) β
  exact Subgroup.subset_closure (polar_case p hi O _ β)

end QIso.Supplement.Realization

namespace QIso.Supplement
universe u v w

theorem matrix_automorphisms (p : ℕ) [Fact p.Prime] : MatrixAutomorphismInput.{v} p := by
  intro K V _ _ _ _ _ _ J s hi r _
  exact Realization.generators p (by omega) r

theorem projective_law (p : ℕ) [Fact p.Prime] : Tensor.Problem.NaturalAction.ProjectiveLaw.{u,v,w} p :=
  projective_of_rows p (recognize_rows p) (automorphisms_of_generators p (matrix_automorphisms p))

end QIso.Supplement
