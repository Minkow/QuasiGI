import Supplement.Hexagon.Coroots
import Mathlib.GroupTheory.Sylow

/-!
# A rank-one step in a gallery

For nonzero parameter the reflected translation has an upper
triangular factor and an opposite translation. This identity
allows a gallery to shorten as well as to lengthen.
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

def pos : Subgroup G where
  carrier := Set.range R.X
  one_mem' := ⟨0,R.zero⟩
  mul_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨_,R.plus a b⟩
  inv_mem' := by
    rintro _ ⟨a,rfl⟩
    exact ⟨_,R.neg a⟩

def negRoot : Subgroup G where
  carrier := Set.range R.Y
  one_mem' := ⟨0,R.opposite_zero⟩
  mul_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨_,R.opposite_plus a b⟩
  inv_mem' := by
    rintro _ ⟨a,rfl⟩
    exact ⟨_,R.opposite_neg a⟩

theorem X_mem (x : K) : R.X x ∈ R.pos := ⟨x,rfl⟩
theorem Y_mem (x : K) : R.Y x ∈ R.negRoot := ⟨x,rfl⟩

theorem pos_card : Nat.card R.pos = Nat.card K :=
  Nat.card_congr (Equiv.ofInjective R.X R.inj).symm

theorem neg_card : Nat.card R.negRoot = Nat.card K :=
  Nat.card_congr (Equiv.ofInjective R.Y R.opposite_inj).symm

def s := R.reflection (-1)

def scale (a : Kˣ) : G := R.j
  (⟨!![(a:K),0;0,(↑a⁻¹:K)],by simp [Matrix.det_fin_two_of]⟩ : SL(2,K))

theorem s_square : R.s * R.s = R.scale (-1) := by
  unfold s reflection X Y scale
  simp only [←map_mul]
  apply congrArg R.j
  apply Subtype.ext
  simp [upper,lower]

theorem swapped : MulAut.conj R.s • R.pos = R.negRoot := by
  apply le_antisymm
  · rintro _ ⟨x,⟨a,rfl⟩,rfl⟩
    change R.s * R.X a * R.s⁻¹ ∈ _
    rw [s,R.reflect,mul_inv_cancel_right]
    exact R.Y_mem _
  rintro _ ⟨a,rfl⟩
  refine ⟨_,R.X_mem (-a),?_⟩
  change R.s * R.X (-a) * R.s⁻¹ = _
  rw [s,R.reflect,mul_inv_cancel_right,neg_neg]

theorem gauss (x : K) (h : x ≠ 0) :
    R.s * R.X x = R.X (-x⁻¹) * R.scale (-(Units.mk0 x h)⁻¹) * R.Y x⁻¹ := by
  unfold s reflection X Y scale
  simp only [←map_mul]
  apply congrArg R.j
  apply Subtype.ext
  simp [upper,lower,h]

end Axis

end QIso.Supplement.Hexagon
