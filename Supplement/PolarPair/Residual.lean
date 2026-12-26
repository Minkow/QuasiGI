import Supplement.Recognition.PerpSpan
import Supplement.PolarPair.Growth

/-!
# Translations with arbitrary perpendicular parameter

The singular vectors generate the perpendicular hyperplane. Each
of their multiples gives a short root in the derived group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Submodule Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}

theorem slides_of_roots [Finite V] [Finite K] (hi : 5 ≤ finrank K V)
    (a : ∀ {v}, Singular O v → O.B x v = 0 → HasShort H O x v)
    (s : Singular O x) (e : O.B x w = 0) : HasSlide H O x w := by
  let U := growth H s
  have generator (v : V) (b : Singular O v) (l : O.B x v = 0) : v ∈ U := by
    have a : Roots H O x v := fun c =>
      a (b.scale c) (by rw [O.B.scale,l,mul_zero])
    exact a.grows s l
  exact available (perp_span hi U generator e)

theorem residual_slide [Finite V] [Finite K] (hi : 5 ≤ finrank K V)
    (s : Singular O x) (e : O.B x w = 0) : HasSlide (Recognition.Derived O) O x w :=
  slides_of_roots hi (fun t p => short_derived hi s t p) s e

end QIso.Supplement.PolarPair
