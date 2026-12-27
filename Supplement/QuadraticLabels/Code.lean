import Supplement.QuadraticLabels.Start

/-!
# Two independent parameters per free pair

All quadratic changes are made while the U-restrictions vanish.
The subsequent linear changes leave the X-restrictions unchanged.
This order avoids a cancellation between a linear character and
its Frobenius translate.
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
variable (D : Frame I ι F)

structure Code (χ : Multiplicative A →* Z) (t a : I → F) (ψ : Multiplicative A →* Z) : Prop where
  line : ∀ x, value ψ (D.L x) = value χ (D.L x)
  linear : ∀ i x, value ψ (D.U i x) = value χ (D.U i x) * value χ (D.Y (a i*x))
  quadratic : ∀ i x, value ψ (D.X i x) = value χ (D.X i x) * value χ (D.L (t i*x^2))

theorem realize (h : D.Ready χ) (t a : I → F) :
    ∃ ψ, Reach ι χ ψ ∧ D.Code χ t a ψ := by
  obtain ⟨f,m,l,y,u,p⟩ := D.bend t
  obtain ⟨g,n,L,_,X,U⟩ := D.mix a
  refine ⟨_,(moves χ m).trans (moves _ n),⟨?_,?_,?_⟩⟩
  · intro x
    rw [eval,L,eval,l]
  · intro i x
    rw [eval,U,add,eval,eval,u,y]
  intro i x
  rw [eval,X,eval,p,add,add,h.zero,mul_one]

theorem decode [Finite F] [CharP F 2] (h : D.Ready χ) {t a r b : I → F}
    (u : D.Code χ t a ψ) (v : D.Code χ r b ψ) : t = r ∧ a = b := by
  constructor
  · funext i
    apply Index.separates (additive χ D.L) h.line
    intro z
    obtain ⟨x,hx⟩ := squares z
    change x^2 = z at hx
    rw [←hx]
    exact mul_left_cancel ((u.quadratic i x).symm.trans (v.quadratic i x))
  funext i
  apply Index.separates (additive χ D.Y) h.anchor
  exact fun x => mul_left_cancel ((u.linear i x).symm.trans (v.linear i x))

theorem pairs [Finite F] [CharP F 2] (h : D.Ready χ) :
    ∃ f : (I → F) × (I → F) → Multiplicative A →* Z, Function.Injective f ∧
      ∀ p, Reach ι χ (f p) ∧ ∀ x, value (f p) (D.L x) = value χ (D.L x) := by
  choose f m b using fun p : (I → F) × (I → F) => D.realize h p.1 p.2
  refine ⟨f,?_,fun p => ⟨m p,(b p).line⟩⟩
  intro p q e
  obtain ⟨j,k⟩ := D.decode h (b p) (e.symm ▸ b q : D.Code χ q.1 q.2 (f p))
  exact Prod.ext j k

end Frame

end QIso.Supplement.QuadraticLabels
