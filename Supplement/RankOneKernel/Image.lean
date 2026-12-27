import Supplement.Amalgam.Sides

/-!
# Rank-one images without an injectivity assumption
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe v
variable {K G : Type v} [Field K] [Group G]

namespace AxisMap
open Pin StringLaw
variable {f g : SL(2,K) →* G}

def std (K : Type v) [Field K] : Axis K SL(2,K) where
  j := MonoidHom.id _
  faithful := Function.injective_id

def U (f : SL(2,K) →* G) (b : Bool) := (side (std K) b).map f
abbrev X (f : SL(2,K) →* G) := U f true
abbrev Y (f : SL(2,K) →* G) := U f false
abbrev x (f : SL(2,K) →* G) (a : K) := f ((std K).X a)
abbrev y (f : SL(2,K) →* G) (a : K) := f ((std K).Y a)
abbrev s (f : SL(2,K) →* G) := f (std K).s

theorem x_mem (f : SL(2,K) →* G) (a : K) : x f a ∈ X f :=
  ⟨_,(std K).X_mem a,rfl⟩

theorem y_mem (f : SL(2,K) →* G) (a : K) : y f a ∈ Y f :=
  ⟨_,(std K).Y_mem a,rfl⟩

theorem conjugate_image (f : SL(2,K) →* G) (a : SL(2,K)) (V : Subgroup SL(2,K)) :
    move (f a) (V.map f) = (move a V).map f := by
  apply le_antisymm
  · rintro _ ⟨_,⟨t,m,rfl⟩,rfl⟩
    exact ⟨_,move_intro a m,by rw [map_mul,map_mul,map_inv]; rfl⟩
  rintro _ ⟨_,⟨t,m,rfl⟩,rfl⟩
  refine ⟨_,show f t ∈ V.map f from ⟨t,m,rfl⟩,?_⟩
  change f a * f t * (f a)⁻¹ = f (a*t*a⁻¹)
  rw [map_mul,map_mul,map_inv]

theorem swap (f : SL(2,K) →* G) (b : Bool) (a : Kˣ) :
    move (f (turn (std K) a)) (U f b) = U f (!b) := by
  rw [U,conjugate_image,turn_side]; rfl

theorem squares (odd : (2:K) ≠ 0) {u : G} (h : u ∈ X f) : ∃ v ∈ X f, v*v = u := by
  obtain ⟨_,⟨t,rfl⟩,rfl⟩ := h
  refine ⟨_,x_mem f (t/2),?_⟩
  unfold x
  rw [←map_mul,←Axis.plus,←two_mul,mul_div_cancel₀ _ odd]

end AxisMap

end QIso.Supplement.SimplyLaced
