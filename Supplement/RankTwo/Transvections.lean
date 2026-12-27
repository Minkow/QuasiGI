import Supplement.SmallDegree.Central

/-!
# Transitivity on a symplectic complement

Use a transvection on the difference of two vectors. A common
partner supplies the intermediate vector for a perpendicular pair.
The two endpoints of the distinguished plane are fixed throughout.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.RankTwo
open Module Submodule Isometry Recognition
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O} {T : Type w} [Group T]

open FullDegree PolarPair Hyperbolic Index
variable (P : Pair O)
local notation "R" => P.part.rest
variable [Finite K] [Finite V]

theorem cross (hi : PolarRange O) (h : Flat O) {y z : R}
    (e : P.residual.B z y ≠ 0) :
    ∃ g : Recognition.Derived O, g.val P.u = P.u ∧ g.val P.v = P.v ∧ g.val y.val = z.val := by
  let w := z - y
  have a : O.B w.val y.val ≠ 0 := by
    change O.B (z.val-y.val) y.val ≠ 0
    rw [O.B.sub_left,(h _).1,sub_zero]
    exact e
  obtain ⟨g,m,l⟩ := Simplicity.long hi (h w.val)
    (SmallDegree.all_admit P h (O.B w.val y.val)⁻¹)
  refine ⟨⟨g,m⟩,?_,?_,?_⟩
  · change g P.u = _
    rw [l,O.B.flip_zero (left P w),mul_zero,zero_smul,add_zero]
  · change g P.v = _
    rw [l,O.B.flip_zero (right P w),mul_zero,zero_smul,add_zero]
  change g y.val = _
  rw [l,inv_mul_cancel₀ a,one_smul]
  change y.val + (z.val-y.val) = _
  rw [add_comm,sub_add_cancel]

theorem complement (hi : PolarRange O) (h : Flat O) {y z : R}
    (n : y ≠ 0) (m : z ≠ 0) :
    ∃ g : Recognition.Derived O, g.val P.u = P.u ∧ g.val P.v = P.v ∧ g.val y.val = z.val := by
  have out {x : R} (b : x ≠ 0) : x ∉ (⊥ : Submodule K R) := by rwa [mem_bot]
  obtain ⟨v,_,p,q⟩ := common_partner P.residual (out n) (out m)
  obtain ⟨g,a,b,c⟩ := cross P hi h (y := y) (z := v) (by rw [p]; exact one_ne_zero)
  obtain ⟨f,i,j,k⟩ := cross P hi h (y := v) (z := z) (fun e => q (P.residual.B.flip_zero e))
  exact ⟨f*g,(congrArg f.val a).trans i,(congrArg f.val b).trans j,(congrArg f.val c).trans k⟩

end QIso.Supplement.RankTwo
