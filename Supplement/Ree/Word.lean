import Supplement.Ree.Rigidity
import Supplement.Ovoid.Squares

/-!
# The missing diagonal sign

Reversal fixes (0,1,1). Translate by that point between reversals,
then by its inverse and reverse again. The word fixes infinity.
Its action on the origin and the central unit determines the last
weight, which already separates the diagonal elements.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Ree
open Equiv Perm Subgroup Ovoid
universe v
variable {K : Type v} [Field K] [CharP K 3]
variable (S : Twist K)

@[simp] theorem chart_reverse (p : Triple K) : S.chart.reverse p = reverse S p := rfl

private theorem flip_fixed : reverse S (0,1,1) = (0,1,1) := by
  simp [reverse,norm,u,v,one_add_one_eq_two,two]

private theorem flip_inverse : reverse S (0,-1,-1) = (-1,-1,-1) := by
  simp [reverse,norm,u,v,one_add_one_eq_two,two]

private theorem flip_axis : reverse S (0,0,1) = (1,0,-1) := by
  simp [reverse,norm,u,v]

private theorem flip_sum : reverse S (1,1,1) = (1,0,1) := by
  simp [reverse,norm,u,v,one_add_one_eq_two,two]

private theorem flip_difference : reverse S (1,-1,-1) = (-1,-1,1) := by
  have h : (-1 : K) - 1 = 1 := by rw [←neg_add',one_add_one_eq_two,minus_two]
  simp [reverse,norm,u,v,one_add_one_eq_two,two,h]

private def signWord : Perm (Option (Triple K)) :=
  S.chart.flip * S.chart.root (0,-1,-1) * S.chart.flip * S.chart.root (0,1,1) * S.chart.flip

private theorem sign_mem : signWord S ∈ S.chart.short := by
  exact S.chart.short.mul_mem (S.chart.short.mul_mem (S.chart.short.mul_mem
    (S.chart.short.mul_mem S.chart.flip_short (S.chart.root_short _)) S.chart.flip_short)
    (S.chart.root_short _)) S.chart.flip_short

private theorem sign_top : signWord S none = none := by
  simp [signWord, S.chart.flip_apply (show ((0,1,1) : Triple K) ≠ 0 by simp),
    flip_fixed,shift]
  exact S.chart.flip_zero

private theorem sign_zero : signWord S (some 0) = some (-1,-1,-1) := by
  simp [signWord, S.chart.flip_apply (show ((0,-1,-1) : Triple K) ≠ 0 by simp),
    flip_inverse]

private theorem sign_axis : signWord S (some (0,0,1)) = some (-1,-1,1) := by
  have j : shift S (0,1,1) (1,0,-1) = (1,1,1) := by simp [shift]
  have k : shift S (0,-1,-1) (1,0,1) = (1,-1,-1) := by simp [shift]
  simp [signWord, S.chart.flip_apply (show ((0,0,1) : Triple K) ≠ 0 by simp),
    S.chart.flip_apply (show ((1,1,1) : Triple K) ≠ 0 by simp),
    S.chart.flip_apply (show ((1,-1,-1) : Triple K) ≠ 0 by simp),flip_axis,
    j,flip_sum,k,flip_difference]

theorem sign_short [Finite K] : S.chart.torus (-1) ∈ S.chart.short := by
  obtain ⟨p,a,e⟩ := S.chart.affine (pair S) (S.chart.short_le (sign_mem S)) (sign_top S)
  have r := (congrArg (fun g : Perm (Option (Triple K)) => g (some 0)) e).trans (sign_zero S)
  simp at r
  have h := (congrArg (fun g : Perm (Option (Triple K)) => g (some (0,0,1))) e).trans (sign_axis S)
  have b : high S a - 1 = 1 := by
    simpa [r,shift,stretch,sub_eq_add_neg] using congrArg (fun z : Triple K => z.2.2) (Option.some.inj h)
  have d : a = -1 := Units.ext (high_injective S (by
    rw [sub_eq_iff_eq_add.mp b,one_add_one_eq_two,two]
    simp))
  have m := S.chart.short.mul_mem (S.chart.short.inv_mem (S.chart.root_short p)) (sign_mem S)
  rw [←e,inv_mul_cancel_left,d] at m
  exact m

end QIso.Supplement.Ree
