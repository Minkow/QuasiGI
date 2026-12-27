import Supplement.CentralCoordinates.Changes

/-!
# Permuting the indices in both signs

One transfer and the two twists at a single index suffice
if the available reindexings are doubly transitive.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.CentralCoordinates
open Equiv
universe u v

namespace Array
variable {I : Type u} {G F : Type v} [Field F] [Group G] {D : Array I F G}
    {σ τ : Perm I} {g h : G} {a : F} {i j : I}

structure Carries (D : Array I F G) (σ : Perm I) (g : G) : Prop where
  z : ∀ u, MulAut.conj g (root D.z u) = root D.z u
  y : ∀ k u, MulAut.conj g (root (D.y k) u) = root (D.y (σ k)) u
  x : ∀ k u, MulAut.conj g (root (D.x k) u) = root (D.x (σ k)) u

namespace Carries

theorem one (D : Array I F G) : D.Carries 1 1 := by
  constructor <;> intros <;> rw [map_one] <;> rfl

variable (c : D.Carries σ g)
include c

theorem mul (d : D.Carries τ h) : D.Carries (σ*τ) (g*h) := by
  constructor
  · intro u
    rw [map_mul,MulAut.mul_apply,d.z,c.z]
  · intro k u
    rw [map_mul,MulAut.mul_apply,d.y,c.y,Perm.mul_apply]
  intro k u
  rw [map_mul,MulAut.mul_apply,d.x,c.x,Perm.mul_apply]

theorem flip : D.flip.Carries σ g := ⟨c.z,c.x,c.y⟩

omit c in
theorem image {x y : G} (e : MulAut.conj g x = y) :
    MulAut.conj (MulAut.conj g h) y = MulAut.conj g (MulAut.conj h x) := by
  rw [←e,MulAut.conj_apply (MulAut.conj g h),MulAut.conj_apply h,map_mul,map_mul,map_inv]

theorem twist (t : D.Twist i a h) : D.Twist (σ i) a (MulAut.conj g h) := by
  constructor
  · intro u
    rw [image (c.z _),t.z,c.z]
  · intro k u
    obtain ⟨l,rfl⟩ := σ.surjective k
    rw [image (c.y _ _),t.y,c.y]
  · intro u
    rw [image (c.x _ _),t.x,map_mul,map_mul,c.x,c.y,c.z]
  intro k n u
  obtain ⟨l,rfl⟩ := σ.surjective k
  rw [image (c.x _ _),t.otherX _ (fun e => n (congrArg σ e)),c.x]

theorem transfer (t : D.Transfer i j a h) : D.Transfer (σ i) (σ j) a (MulAut.conj g h) := by
  constructor
  · intro u
    rw [image (c.z _),t.z,c.z]
  · intro u
    rw [image (c.y _ _),t.y,map_mul,c.y,c.y]
  · intro u
    rw [image (c.x _ _),t.x,map_mul,c.x,c.x]
  · intro k n u
    obtain ⟨l,rfl⟩ := σ.surjective k
    rw [image (c.y _ _),t.otherY _ (fun e => n (congrArg σ e)),c.y]
  intro k n u
  obtain ⟨l,rfl⟩ := σ.surjective k
  rw [image (c.x _ _),t.otherX _ (fun e => n (congrArg σ e)),c.x]

end Carries

end Array

end QIso.Supplement.CentralCoordinates
