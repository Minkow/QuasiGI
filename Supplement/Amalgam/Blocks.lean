import Supplement.Pinning.Turn
import Supplement.Gallery.Motion

/-!
# The two coordinates of a root string are intrinsic commutators

Each simple direction normalizes their join. Taking the
commutator with the join recovers the opposite coordinate.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe v
variable {K G : Type v} [Field K] [Group G]

namespace StringLaw
variable {A B C : Subgroup G}

theorem quiet (e : ⁅A,B⁆ = ⊥) {g h : G} (a : g ∈ A) (b : h ∈ B) : Commute g h :=
  commutatorElement_eq_one_iff_commute.mp
    (mem_bot.mp (e.le (commutator_mem_commutator a b)))

theorem product (g x y : G) :
    ⁅g,x*y⁆ = ⁅g,x⁆ * MulAut.conj x ⁅g,y⁆ := by
  apply mul_right_cancel (b := x*y)
  rw [←Pin.subtract,map_mul,Pin.subtract (x := g) (y := x),Pin.subtract (x := g) (y := y),
    MulAut.conj_apply x,mul_assoc ⁅g,x⁆,mul_assoc ⁅g,x⁆,mul_assoc (x * ⁅g,y⁆),
    inv_mul_cancel_left,mul_assoc]

theorem normalizes (h : ⁅A,B⁆ ≤ B) : A ≤ B.normalizer := by
  have m (a : G) (v : a ∈ A) (b : G) (w : b ∈ B) : a*b*a⁻¹ ∈ B := by
    change MulAut.conj a b ∈ B
    rw [Pin.subtract]
    exact B.mul_mem (h (commutator_mem_commutator v w)) w
  intro x hx
  apply mem_normalizer_iff.mpr
  intro y
  refine ⟨m _ hx _,fun u => ?_⟩
  have t := m _ (A.inv_mem hx) _ u
  rwa [inv_inv,←mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right] at t

theorem block (h : ⁅A,B⁆ = C) (e : ⁅A,C⁆ = ⊥) (k : ⁅B,C⁆ = ⊥) :
    ⁅A,B ⊔ C⁆ = C := by
  refine le_antisymm (commutator_le.mpr ?_) (h.ge.trans (commutator_mono le_rfl le_sup_left))
  intro x hx y hy
  have t : B ≤ C.normalizer := normalizes (k.le.trans bot_le)
  change y ∈ (↑(B ⊔ C) : Set G) at hy
  rw [coe_mul_of_left_le_normalizer_right _ _ t] at hy
  obtain ⟨b,v,c,w,rfl⟩ := Set.mem_mul.mp hy
  rw [product,commutatorElement_eq_one_iff_commute.mpr (quiet e hx w),map_one,mul_one]
  exact h.le (commutator_mem_commutator hx v)

theorem conjugate (g : G) (A B : Subgroup G) :
    move g ⁅A,B⁆ = ⁅move g A,move g B⁆ :=
  map_commutator A B (MulAut.conj g).toMonoidHom

theorem swap_back (R : Axis K G) : move R.s R.negRoot = R.pos := by
  have h (t : K) : R.s * R.Y t = R.X (-t) * R.s := by
    unfold Axis.s Axis.reflection Axis.X Axis.Y
    simp only [←map_mul]
    apply congrArg R.j
    apply Subtype.ext
    simp [Axis.upper,Axis.lower]
  apply le_antisymm
  · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    change R.s * R.Y t * R.s⁻¹ ∈ _
    rw [h,mul_inv_cancel_right]
    exact R.X_mem _
  rintro _ ⟨t,rfl⟩
  refine ⟨_,R.Y_mem (-t),?_⟩
  change R.s * R.Y (-t) * R.s⁻¹ = _
  rw [h,mul_inv_cancel_right,neg_neg]

end StringLaw

end QIso.Supplement.SimplyLaced
