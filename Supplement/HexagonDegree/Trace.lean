import Supplement.Shears.Degree
import Mathlib.RingTheory.Trace.Basic

/-!
# Two shears on the highest long root

The three commuting coordinates correspond to 2α+β, 3α+β
and 3α+2β, with α short. In the split case the coefficient
of the first shear has to be invertible. For a cubic extension
the trace is onto even in characteristic three.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open Equiv Multiplicative
universe w

variable [Algebra F K]

structure TraceRoots (K F G : Type v) [Field K] [Field F] [Algebra F K] [Group G] where
  block : Multiplicative ((K × F) × F) →* G
  nonzero : block (ofAdd ((0,0),1)) ≠ 1
  short : ∀ u : K, ∃ g : G, ∀ x y z,
    MulAut.conj g (block (ofAdd ((x,y),z))) =
      block (ofAdd ((x,y),z+Algebra.trace F K (u*x)))
  long : ∀ t : F, ∃ g : G, ∀ x y z,
    MulAut.conj g (block (ofAdd ((x,y),z))) = block (ofAdd ((x,y),z+t*y))
  diagonal : ∀ a : Fˣ, ∃ g : G, ∀ x y z,
    MulAut.conj g (block (ofAdd ((x,y),z))) = block (ofAdd ((x,↑a⁻¹*y),a*z))

namespace TraceRoots

def pair (u x : K × F) := Algebra.trace F K (u.1*x.1) + u.2*x.2

theorem perfect [Finite K] [Finite F] (u v : K × F) (n : u ≠ v) :
    Function.Surjective (fun x => pair u x - pair v x) := by
  intro z
  by_cases k : u.1 = v.1
  · have m : u.2 ≠ v.2 := fun e => n (Prod.ext k e)
    refine ⟨(0,z/(u.2-v.2)),?_⟩
    simp only [pair,mul_zero,map_zero,zero_add,←sub_mul,mul_div_cancel₀ _ (sub_ne_zero.mpr m)]
  obtain ⟨t,e⟩ := Algebra.trace_surjective F K z
  refine ⟨(t/(u.1-v.1),0),?_⟩
  simp only [pair,mul_zero,add_zero,←map_sub,←sub_mul,mul_div_cancel₀ _ (sub_ne_zero.mpr k),e]

def shear (a : Fˣ) (u : K × F) : (K × F) × F →+ (K × F) × F :=
  AddMonoidHom.mk' (fun p => ((p.1.1,↑a⁻¹*p.1.2),(a:F)*(p.2+pair u p.1))) (by
    rintro ⟨⟨x,y⟩,z⟩ ⟨⟨d,e⟩,f⟩
    simp [pair,mul_add]
    ring)

variable (R : TraceRoots K F G)

def direction [Finite K] [Finite F] : Shears.Direction R.block F (K × F) where
  axis := { toFun := fun z => ((0,0),z), map_zero' := rfl, map_add' := by simp }
  nonzero := R.nonzero
  start x := (x,0)
  base a x := ((x.1,↑a⁻¹*x.2),0)
  pair := pair
  onto := perfect
  move := shear
  scale a t z := by simp [shear,pair]
  shift a t x := by simp [shear]
  conjugate := by
    rintro a ⟨u,t⟩
    obtain ⟨g,e⟩ := R.short u
    obtain ⟨h,f⟩ := R.long t
    obtain ⟨d,k⟩ := R.diagonal a
    refine ⟨d*(h*g),?_⟩
    rintro ⟨⟨x,y⟩,z⟩
    rw [map_mul,map_mul,MulAut.mul_apply,MulAut.mul_apply,e,f,k,add_assoc]
    rfl

include R in
theorem degree [Finite K] [Finite F] {X : Type w} [Finite X]
    (ρ : G →* Perm X) (i : Function.Injective ρ) :
    Nat.card K * Nat.card F ^ 2 ≤ Nat.card X := by
  have h := R.direction.degree ρ i
  rw [Nat.card_prod,mul_left_comm,←sq] at h
  exact h

end TraceRoots

end QIso.Supplement.Hexagon
