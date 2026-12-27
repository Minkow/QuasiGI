import Supplement.QuadraticLabels.Collect

/-!
# A frame from one-coordinate conjugations

The correction for a quadratic move is a sum of two coordinates
fixed by the other quadratic moves. Each linear correction is on
the fixed anchor.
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

def ofSingle [Finite I] (L Y : F →+ A) (pivot : I) (U X : I → F →+ A)
    (scale : ∀ a : Fˣ, ∃ f, Acts ι f ∧ ∀ x, f (L x) = L (a*x))
    (readU : ∃ f, Acts ι f ∧ (∀ x, f (L x) = L x) ∧ ∀ x, f (Y x) = U pivot x)
    (readX : ∃ f, Acts ι f ∧ (∀ x, f (L x) = L x) ∧ ∀ x, f (Y x) = X pivot x)
    (mix : ∀ i a, ∃ f, Single ι L Y X U i f ∧ ∀ x, f (U i x) = U i x + Y (a*x))
    (bend : ∀ i t, ∃ f, Single ι L Y U X i f ∧
      ∀ x, f (X i x) = X i x + U i (t*x) + L (t*x^2)) :
    Frame I ι F where
  L := L
  Y := Y
  U := U
  X := X
  pivot := pivot
  scale := scale
  readU := readU
  readX := readX
  mix a := by
    obtain ⟨f,m,p,k⟩ := simultaneous (fun i x => Y (a i*x))
      (fun _ h _ _ => h.anchor _) (fun i => mix i (a i))
    exact ⟨f,m,p.line,p.anchor,p.rest,k⟩
  bend t := by
    have b (i : I) : ∃ f, Single ι L Y U X i f ∧
        ∀ x, f (X i x) = X i x + (U i (t i*x) + L (t i*x^2)) := by
      obtain ⟨f,h,p⟩ := bend i (t i)
      exact ⟨f,h,fun x => by rw [p,add_assoc]⟩
    obtain ⟨f,m,p,k⟩ := simultaneous (fun i x => U i (t i*x) + L (t i*x^2))
      (fun _ h _ _ => by rw [map_add,h.rest,h.line]) b
    exact ⟨f,m,p.line,p.anchor,p.rest,fun i x => by rw [k,add_assoc]⟩

end QIso.Supplement.QuadraticLabels
