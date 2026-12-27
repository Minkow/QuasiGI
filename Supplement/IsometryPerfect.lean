import Supplement.Simplicity.Generation

/-!
# Perfection by taking commutators of slides

The same commutator identities giving short and long roots in
the derived group now apply inside that group. They put every
translation in the second derived group.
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

variable [Finite K] [Finite V] (hi : 5 ≤ finrank K V)
include hi

theorem deep_short (s : Singular O x) (t : Singular O y) (p : O.B x y = 0) :
    HasShort ⁅Recognition.Derived O,Recognition.Derived O⁆ O x y :=
  commutator_short (inside O) (fun u b => residual_slide (.inl hi) u b) hi s t p

theorem deep_long (s : Singular O x) {t : K} (a : PolarPair.Admits O t) :
    HasLong ⁅Recognition.Derived O,Recognition.Derived O⁆ O x t :=
  commutator_long (.inl hi) (inside O) (fun v w b => short_derived hi v w b)
    (fun v w b => deep_short hi v w b) (fun v => long (.inl hi) v a) s a

theorem deep (O : Model K V) :
    elementary O ≤ ⁅Recognition.Derived O,Recognition.Derived O⁆ := by
  apply (Subgroup.closure_le _).mpr
  rintro g ⟨m,x,n,s,w,t,p,h⟩
  have b := slides_of_roots (.inl hi) (fun a u => deep_short hi s a u) s p
  exact prescribe b s n p ((Subgroup.commutator_le_self _).trans (inside O))
    (fun _ a => deep_long hi s a) h (inside O m)

end QIso.Supplement.Simplicity

namespace QIso.Supplement.Isometry
open Module Polar Separation
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V]

theorem perfect (O : Model K V) (high : 5 ≤ finrank K V) :
    Perfect (⊤ : Subgroup (⁅fullGroup O,fullGroup O⁆ : Subgroup _)) := by
  apply perfect_subgroup
  exact le_antisymm (Subgroup.commutator_le_self _)
    ((Simplicity.generates high O).ge.trans (Simplicity.deep high O))

end QIso.Supplement.Isometry
