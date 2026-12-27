import Supplement.QuadraticLabels.Characters

/-!
# Paired central coordinates and quadratic shears

All displayed identities are on additive parameters. Each
endomorphism used here lies over one ambient conjugation. No
conditions are imposed on coordinates that do not appear in a
given identity.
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

abbrev Acts (ι : Multiplicative A →* G) (f : A →+ A) :=
  Motion ι (AddMonoidHom.toMultiplicative f)

structure Frame (I : Type u) (ι : Multiplicative A →* G) (F : Type v) [Field F] where
  L : F →+ A
  Y : F →+ A
  pivot : I
  U : I → F →+ A
  X : I → F →+ A
  scale : ∀ a : Fˣ, ∃ f, Acts ι f ∧ ∀ x, f (L x) = L (a*x)
  readU : ∃ f, Acts ι f ∧ (∀ x, f (L x) = L x) ∧ ∀ x, f (Y x) = U pivot x
  readX : ∃ f, Acts ι f ∧ (∀ x, f (L x) = L x) ∧ ∀ x, f (Y x) = X pivot x
  mix : ∀ a : I → F, ∃ f, Acts ι f ∧ (∀ x, f (L x) = L x) ∧
    (∀ x, f (Y x) = Y x) ∧ (∀ i x, f (X i x) = X i x) ∧
    ∀ i x, f (U i x) = U i x + Y (a i*x)
  bend : ∀ t : I → F, ∃ f, Acts ι f ∧ (∀ x, f (L x) = L x) ∧
    (∀ x, f (Y x) = Y x) ∧ (∀ i x, f (U i x) = U i x) ∧
    ∀ i x, f (X i x) = X i x + U i (t i*x) + L (t i*x^2)

def pull (χ : Multiplicative A →* Z) (f : A →+ A) :=
  χ.comp (AddMonoidHom.toMultiplicative f)

theorem eval (χ : Multiplicative A →* Z) (f : A →+ A) (b : A) :
    value (pull χ f) b = value χ (f b) := rfl

theorem moves (χ : Multiplicative A →* Z) {f : A →+ A} (h : Acts ι f) :
    Reach ι χ (pull χ f) := ⟨_,h,rfl⟩

namespace Frame
variable (D : Frame I ι F)

theorem scaled (χ : Multiplicative A →* Z) (a : Fˣ) :
    ∃ ψ, Reach ι χ ψ ∧ ∀ x, value ψ (D.L x) = value χ (D.L (a*x)) := by
  obtain ⟨f,h,m⟩ := D.scale a
  exact ⟨_,moves χ h,fun x => by rw [eval,m]⟩

end Frame

end QIso.Supplement.QuadraticLabels
