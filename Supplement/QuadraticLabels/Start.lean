import Supplement.QuadraticLabels.Moves

/-!
# An active anchor and one vanishing coordinate

If both candidate restrictions vanish, the quadratic shear makes
one of them nontrivial. A scalar multiple of the resulting anchor
then cancels the restriction on the first free coordinate.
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

theorem read {W : F →+ A} (n : ∃ x, value χ (W x) ≠ 1)
    (e : ∃ f, Acts ι f ∧ (∀ x, f (D.L x) = D.L x) ∧ ∀ x, f (D.Y x) = W x) :
    ∃ ψ, Reach ι χ ψ ∧ (∀ x, value ψ (D.L x) = value χ (D.L x)) ∧
      ∃ x, value ψ (D.Y x) ≠ 1 := by
  obtain ⟨f,h,l,d⟩ := e
  obtain ⟨x,b⟩ := n
  refine ⟨_,moves χ h,fun x => by rw [eval,l],x,?_⟩
  rwa [eval,d]

variable [Finite F] [CharP F 2]

theorem anchor (n : ∃ x, value χ (D.L x) ≠ 1) :
    ∃ ψ, Reach ι χ ψ ∧ (∀ x, value ψ (D.L x) = value χ (D.L x)) ∧
      ∃ x, value ψ (D.Y x) ≠ 1 := by
  by_cases h : ∃ x, value χ (D.U D.pivot x) ≠ 1
  · exact D.read h D.readU
  by_cases k : ∃ x, value χ (D.X D.pivot x) ≠ 1
  · exact D.read k D.readX
  push_neg at h k
  obtain ⟨z,b⟩ := n
  obtain ⟨x,hx⟩ := squares z
  change x^2 = z at hx
  obtain ⟨f,m,l,_,_,e⟩ := D.bend 1
  have j : ∃ w, value (pull χ f) (D.X D.pivot w) ≠ 1 := by
    refine ⟨x,?_⟩
    simpa only [eval,e,add,h,k,Pi.one_apply,one_mul,hx] using b
  obtain ⟨ψ,q,p,s⟩ := D.read j D.readX
  exact ⟨ψ,(moves χ m).trans q,fun w => by rw [p,eval,l],s⟩

structure Ready (χ : Multiplicative A →* Z) : Prop where
  line : ∃ x, value χ (D.L x) ≠ 1
  anchor : ∃ x, value χ (D.Y x) ≠ 1
  zero : ∀ i x, value χ (D.U i x) = 1

theorem ready [Finite Z] (c : PrimeLine Z) (n : ∃ x, value χ (D.L x) ≠ 1) :
    ∃ ψ, Reach ι χ ψ ∧ (∀ x, value ψ (D.L x) = value χ (D.L x)) ∧ D.Ready ψ := by
  obtain ⟨ψ,r,l,h⟩ := D.anchor n
  choose a p using fun i => cancel c h (D.U i)
  obtain ⟨f,m,z,u,_,d⟩ := D.mix a
  obtain ⟨x,b⟩ := n
  obtain ⟨y,k⟩ := h
  refine ⟨_,r.trans (moves ψ m),fun w => by rw [eval,z,l],⟨⟨x,?_⟩,⟨y,?_⟩,?_⟩⟩
  · rwa [eval,z,l]
  · rwa [eval,u]
  intro i w
  rw [eval,d,add,p]

end Frame

end QIso.Supplement.QuadraticLabels
