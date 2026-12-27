import Supplement.QuadraticLabels.Code

/-!
# Recovering the scalar and the paired parameters

All pairs of tuples are made separately for each scale. The character
on the common line distinguishes the scales, regardless of the
normalizations chosen for the other coordinates.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.QuadraticLabels
open Amplification Index Multiplicative
universe v t u w
variable {I : Type u} {F A G : Type v} [Field F] [AddCommGroup A] [Group G]
  {ι : Multiplicative A →* G} {Z : Type t} [CommGroup Z]
  {χ ψ : Multiplicative A →* Z}

namespace Frame
variable (D : Frame I ι F) [Finite F] [CharP F 2] [Finite Z]

theorem family (c : PrimeLine Z) (h : ∃ x, value χ (D.L x) ≠ 1) (a : Fˣ) :
    ∃ f : (I → F) × (I → F) → Multiplicative A →* Z, Function.Injective f ∧
      ∀ p, Reach ι χ (f p) ∧ ∀ x, value (f p) (D.L x) = value χ (D.L (a*x)) := by
  obtain ⟨ψ,m,l⟩ := D.scaled χ a
  obtain ⟨x,n⟩ := h
  have b : ∃ y, value ψ (D.L y) ≠ 1 := by
    refine ⟨x/a,?_⟩
    rwa [l,mul_div_cancel₀ _ a.ne_zero]
  obtain ⟨φ,r,e,k⟩ := D.ready c b
  obtain ⟨f,i,t⟩ := D.pairs k
  refine ⟨f,i,fun p => ⟨m.trans (r.trans (t p).1),fun y => ?_⟩⟩
  rw [(t p).2,e,l]

theorem growth [Finite A] [Finite I] (c : PrimeLine Z) :
    Growth ι (lift D.L) Z ((Nat.card F - 1) * Nat.card F ^ (2 * Nat.card I)) := by
  intro χ n
  have h := (active χ D.L).mp n
  choose f i u using D.family c h
  let g := fun p : Fˣ × (I → F) × (I → F) => f p.1 p.2
  have b : Function.Injective g := by
    rintro ⟨a,p⟩ ⟨d,q⟩ e
    change f a p = f d q at e
    have t : a = d := by
      apply Units.ext
      apply Index.separates (additive χ D.L) h
      intro z
      exact ((u a p).2 z).symm.trans ((congrArg (fun y => value y (D.L z)) e).trans ((u d q).2 z))
    subst d
    exact Prod.ext rfl (i a e)
  have v (p : Fˣ × (I → F) × (I → F)) : (g p).comp (lift D.L) ≠ 1 := by
    obtain ⟨x,k⟩ := h
    apply (active _ _).mpr
    refine ⟨x/p.1,?_⟩
    change value (f p.1 p.2) (D.L _) ≠ 1
    rwa [(u p.1 p.2).2,mul_div_cancel₀ _ p.1.ne_zero]
  have a := encode g b (fun p => (u p.1 p.2).1) v
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fun,Nat.card_units,←pow_add,←two_mul] at a
  exact a

end Frame

end QIso.Supplement.QuadraticLabels
