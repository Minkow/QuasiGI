import Supplement.Index.Support

/-!
# Transport along an ambient conjugation

An endomorphism lifting conjugation need not be invertible if the
map to the ambient group has a kernel. Only the forward direction
on the parameters is used.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Supplement
open Subgroup Index MulAction
universe u v w t s
variable {G : Type v} [Group G] {C R : Subgroup G} {X : Type w}
  {Z : Type t} [CommGroup Z]

namespace Amplification
open Equiv

variable {A : Type u} [Group A] {U : Type s} [Group U] {ι : A →* G}
  {χ ψ ω : A →* Z} {f g : A →* A}

def Motion (ι : A →* G) (f : A →* A) : Prop :=
  ∃ h : G, ∀ b, ι (f b) = MulAut.conj h (ι b)

theorem Motion.compose (a : Motion ι f) (b : Motion ι g) : Motion ι (f.comp g) := by
  obtain ⟨k,p⟩ := a
  obtain ⟨l,q⟩ := b
  refine ⟨k*l,fun x => ?_⟩
  rw [MonoidHom.comp_apply,p,q,map_mul]
  rfl

theorem Motion.map (h : Motion ι f) (π : G →* U) : Motion (π.comp ι) f := by
  obtain ⟨k,p⟩ := h
  refine ⟨π k,fun x => ?_⟩
  rw [MonoidHom.comp_apply,p,MulAut.conj_apply,map_mul,map_mul,map_inv]
  rfl

def Reach (ι : A →* G) (χ ψ : A →* Z) : Prop :=
  ∃ f, Motion ι f ∧ χ.comp f = ψ

theorem Reach.refl (ι : A →* G) (χ : A →* Z) : Reach ι χ χ := by
  refine ⟨MonoidHom.id _,⟨1,fun x => ?_⟩,rfl⟩
  rw [map_one]
  rfl

theorem Reach.trans (a : Reach ι χ ψ) (b : Reach ι ψ ω) : Reach ι χ ω := by
  obtain ⟨f,h,rfl⟩ := a
  obtain ⟨g,k,rfl⟩ := b
  exact ⟨_,h.compose k,rfl⟩

theorem Reach.map (h : Reach ι χ ψ) (π : G →* U) : Reach (π.comp ι) χ ψ := by
  obtain ⟨f,a,rfl⟩ := h
  exact ⟨_,a.map π,rfl⟩

def Observes (ι : A →* G) (ρ : G →* Perm X) (χ : A →* Z) : Prop :=
  letI := MulAction.compHom X (ρ.comp ι)
  ∃ x : X, stabilizer A x ≤ χ.ker

theorem Reach.support {ρ : G →* Perm X} (a : Reach ι χ ψ) (b : Observes ι ρ χ) :
    Observes ι ρ ψ := by
  obtain ⟨f,⟨g,m⟩,rfl⟩ := a
  letI := MulAction.compHom X (ρ.comp ι)
  obtain ⟨x,h⟩ := b
  refine ⟨(ρ g)⁻¹ x,?_⟩
  intro y e
  apply h (x := f y)
  change ρ (ι (f y)) x = x
  rw [m,MulAut.conj_apply,map_mul,map_mul,map_inv,Perm.mul_apply,Perm.mul_apply]
  change ρ (ι y) ((ρ g)⁻¹ x) = (ρ g)⁻¹ x at e
  rw [e,Perm.apply_inv_self]

end Amplification

end QIso.Supplement
