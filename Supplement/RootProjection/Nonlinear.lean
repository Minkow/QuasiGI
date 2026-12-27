import Supplement.OctagonWeights.Units

/-!
# Incompatible additive and central characters

An equivariant additive map would make the Suzuki weight
additive. The argument also applies after a field automorphism
on the target.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Suzuki
universe u v w

variable {F : Type v} [Field F] [CharP F 2] (S : Suzuki.Twist F)

theorem erase_map [Finite F] (σ : F ≃+* F) (f : F → F)
    (a : ∀ x y, f (x+y) = f x + f y)
    (h : ∀ b : Fˣ, ∀ t, f (↑(rho S b)*t) = σ b * f t) (t : F) : f t = 0 := by
  by_contra n
  have z : f 0 = 0 := by simpa using (a 0 0).symm
  have w (x : F) : f (wt S x * t) = σ x * f t := by
    by_cases e : x = 0
    · simp [e,z]
    exact h (Units.mk0 x e) t
  apply wt_not_add S
  intro x y
  obtain ⟨u,k⟩ := wt_onto S (wt S x + wt S y)
  have p := w u
  rw [k,add_mul,a,w,w,←add_mul,←map_add] at p
  rw [σ.injective (mul_right_cancel₀ n p),k]

end QIso.Supplement.Octagon
