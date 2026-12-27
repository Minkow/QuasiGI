import Supplement.CentralCoordinates.Ambient

/-!
# Ambient relations on individual coordinates

The two families of transformations are specified one conjugator
at a time. The equations on the group elements are enough to
construct all the endomorphisms of the binary label space.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.CentralCoordinates
open Subgroup Multiplicative QuadraticLabels
universe u v w
variable {G F : Type v} [Group G] [Field F] {I : Type u}

namespace Block
variable {B : Block G}

structure Step (L Y : B.Line F) (S T : I → B.Line F) (i : I) (g : G) : Prop where
  stays : B.Preserves g
  line : ∀ x, MulAut.conj g (atPoint L x) = atPoint L x
  anchor : ∀ x, MulAut.conj g (atPoint Y x) = atPoint Y x
  rest : ∀ j x, MulAut.conj g (atPoint (S j) x) = atPoint (S j) x
  away : ∀ j, j ≠ i → ∀ x, MulAut.conj g (atPoint (T j) x) = atPoint (T j) x

theorem Step.single {L Y : B.Line F} {S T : I → B.Line F} {i : I} {g : G}
    (h : Step L Y S T i g) :
    Single B.includeMap (coord L) (coord Y) (fun j => coord (S j)) (fun j => coord (T j))
      i (linear h.stays) :=
  ⟨⟨fix h.stays h.line,fix h.stays h.anchor,fun j => fix h.stays (h.rest j)⟩,
    acts h.stays,fun j n => fix h.stays (h.away j n)⟩

structure Strings (B : Block G) (I : Type u) (F : Type v) [Field F] where
  L : B.Line F
  Y : B.Line F
  pivot : I
  U : I → B.Line F
  X : I → B.Line F
  scale : ∀ a : Fˣ, ∃ g, B.Preserves g ∧
    ∀ x, MulAut.conj g (atPoint L x) = atPoint L (a*x)
  readU : ∃ g, B.Preserves g ∧ (∀ x, MulAut.conj g (atPoint L x) = atPoint L x) ∧
    ∀ x, MulAut.conj g (atPoint Y x) = atPoint (U pivot) x
  readX : ∃ g, B.Preserves g ∧ (∀ x, MulAut.conj g (atPoint L x) = atPoint L x) ∧
    ∀ x, MulAut.conj g (atPoint Y x) = atPoint (X pivot) x
  mix : ∀ i a, ∃ g, Step L Y X U i g ∧ ∀ x,
    MulAut.conj g (atPoint (U i) x) = atPoint (U i) x * atPoint Y (a*x)
  bend : ∀ i t, ∃ g, Step L Y U X i g ∧ ∀ x,
    MulAut.conj g (atPoint (X i) x) =
      atPoint (X i) x * atPoint (U i) (t*x) * atPoint L (t*x^2)

namespace Strings
variable (D : B.Strings I F)

def frame [Finite I] : Frame I B.includeMap F := by
  apply ofSingle (coord D.L) (coord D.Y) D.pivot (fun i => coord (D.U i)) (fun i => coord (D.X i))
  · intro a
    obtain ⟨g,h,p⟩ := D.scale a
    exact ⟨_,acts h,fun x => B.faithful (p x)⟩
  · obtain ⟨g,h,p,q⟩ := D.readU
    exact ⟨_,acts h,fix h p,maps h q⟩
  · obtain ⟨g,h,p,q⟩ := D.readX
    exact ⟨_,acts h,fix h p,maps h q⟩
  · intro i a
    obtain ⟨g,h,p⟩ := D.mix i a
    refine ⟨_,h.single,fun x => B.faithful ?_⟩
    rw [point_add]
    exact p x
  intro i t
  obtain ⟨g,h,p⟩ := D.bend i t
  refine ⟨_,h.single,fun x => B.faithful ?_⟩
  rw [point_add,point_add]
  exact p x

end Strings

end Block

end QIso.Supplement.CentralCoordinates
