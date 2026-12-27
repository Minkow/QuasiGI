import Supplement.Chamber.Labels

/-!
# Commutators eliminate the field labels

The Galois group over a finite prime field is cyclic. In a
commutator of two semilinear actions, the field parts cancel,
leaving a scalar.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup MulAction
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]

namespace Axis
variable (R : Axis K G)

def scalars : Subgroup (MulAut G) where
  carrier := {f | ∃ u : Kˣ, ∀ x, f (R.X x) = R.X (u*x)}
  one_mem' := ⟨1,fun x => by simp⟩
  mul_mem' := by
    rintro f g ⟨a,h⟩ ⟨b,k⟩
    exact ⟨a*b,fun x => by rw [MulAut.mul_apply,k,h,Units.val_mul,mul_assoc]⟩
  inv_mem' := by
    rintro f ⟨a,h⟩
    refine ⟨a⁻¹,fun x => f.injective ?_⟩
    rw [MulAut.apply_inv_self,h,←mul_assoc,←Units.val_mul,mul_inv_cancel,Units.val_one,one_mul]

theorem scalar_commute {f g : MulAut G} (u : f ∈ R.scalars) (v : g ∈ R.scalars) (x : K) :
    (f*g) (R.X x) = (g*f) (R.X x) := by
  obtain ⟨a,h⟩ := u
  obtain ⟨b,k⟩ := v
  rw [MulAut.mul_apply,MulAut.mul_apply,k,h,h,k,mul_left_comm]

theorem commutator_scalar [Finite K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    {f g : MulAut G} {u v : Kˣ} {σ τ : K ≃ₐ[ZMod p] K}
    (h : ∀ x, f (R.X x) = R.X (u*σ x)) (k : ∀ x, g (R.X x) = R.X (v*τ x)) :
    f*g*f⁻¹*g⁻¹ ∈ R.scalars := by
  have w : σ * τ = τ * σ := IsCyclic.commutative.comm _ _
  have z : ∀ x, σ (τ x) = τ (σ x) := fun x => DFunLike.congr_fun w x
  let a : Kˣ := u * (Units.map σ.toAlgHom.toMonoidHom v)
  let b : Kˣ := v * (Units.map τ.toAlgHom.toMonoidHom u)
  have t (x : K) : (f*g) (R.X x) = R.X (a * τ (σ x)) := by
    rw [MulAut.mul_apply,k,h,map_mul,z,←mul_assoc]
    rfl
  have y (x : K) : (g*f) (R.X x) = R.X (b * τ (σ x)) := by
    rw [MulAut.mul_apply,h,k,map_mul,←mul_assoc]
    rfl
  refine ⟨a*b⁻¹,fun x => ?_⟩
  obtain ⟨s,e⟩ := (τ.surjective.comp σ.surjective) (↑b⁻¹ * x)
  change τ (σ s) = _ at e
  have q := y s
  rw [e,←mul_assoc,←Units.val_mul,mul_inv_cancel,Units.val_one,one_mul] at q
  have m : f*g*f⁻¹*g⁻¹ = f*g*(g*f)⁻¹ := by rw [mul_inv_rev,mul_assoc]
  rw [m,←q,MulAut.mul_apply,MulAut.inv_apply_self,t,e,←mul_assoc,←Units.val_mul]

end Axis

end QIso.Supplement.Hexagon
