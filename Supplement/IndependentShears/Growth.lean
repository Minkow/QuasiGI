import Supplement.IndependentShears.Collect

/-!
# Reading every correction from a single character

Restriction to the central line first recovers the scale. With the
scale fixed, cancellation on one label at a time recovers all shear
parameters. No nondegeneracy on the other labels is assumed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.IndependentShears
open Subgroup CentralCoordinates QuadraticLabels Amplification Multiplicative
universe u v w

variable {I : Type u} {F G : Type v} [Field F] [Group G]

namespace Family
variable (D : Family I F G) [CharP F 2]
variable [Finite I] [Finite G] {Z : Type w} [CommGroup Z] [Finite Z]

theorem growth :
    Growth D.block.includeMap (lift D.L) Z ((Nat.card F - 1) * Nat.card F ^ Nat.card I) := by
  intro χ n
  have h := (active χ D.L).mp n
  choose s m l using D.scalar
  choose f p k y using D.shears
  let g := fun b : Fˣ × (I → F) => pull (pull χ (s b.1)) (f b.2)
  have line (a : Fˣ) (t : I → F) (x : F) :
      value (g (a,t)) (D.L x) = value χ (D.L (a*x)) := by
    dsimp only [g]
    rw [eval,k,eval,l]
  have i : Function.Injective g := by
    rintro ⟨a,t⟩ ⟨b,u⟩ e
    have r : a = b := by
      apply Units.ext
      apply Index.separates (QuadraticLabels.additive χ D.L) h
      intro x
      rw [←line a t,←line b u,e]
    subst b
    refine Prod.ext rfl ?_
    change t = u
    funext j
    have v : (a : F) * t j = a * u j := by
      apply Index.separates (QuadraticLabels.additive χ D.L) h
      intro x
      have q := congrArg (fun ψ => value ψ (D.Y j x)) e
      dsimp only [g] at q
      simp only [eval,y,l,QuadraticLabels.add] at q
      rw [mul_assoc,mul_assoc]
      exact mul_left_cancel q
    exact mul_left_cancel₀ a.ne_zero v
  have v (b : Fˣ × (I → F)) : (g b).comp (lift D.L) ≠ 1 := by
    obtain ⟨x,q⟩ := h
    apply (active _ _).mpr
    refine ⟨x/b.1,?_⟩
    rw [line b.1 b.2,mul_div_cancel₀ _ b.1.ne_zero]
    exact q
  have b := encode g i (fun t => (moves χ (m t.1)).trans (moves _ (p t.2))) v
  rw [Nat.card_prod,Nat.card_fun,Nat.card_units] at b
  exact b

end Family

end QIso.Supplement.IndependentShears
