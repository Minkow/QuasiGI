import Supplement.Ree.Regular
import Supplement.Ree.Action

/-!
# Simplicity of the small Ree permutation group

Use the central unit as translation parameter. The resulting
affine word has last weight one, so its diagonal is the identity.
This works also in the smallest field allowed by the model.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Ree
open Equiv Perm Subgroup Ovoid
universe v
variable {K : Type v} [Field K] [CharP K 3]
variable (S : Twist K)

private theorem at_opp : reverse S (-1,1,1) = (1,1,-1) := by
  have b : (-1 : K) - 1 = 1 := by rw [←neg_add',one_add_one_eq_two,minus_two]
  simp [reverse,norm,u,v,one_add_one_eq_two,two,b,show (-1:K)^3 = -1 by ring]

private theorem at_first : reverse S (1,0,0) = (-1,-1,0) := by
  simp [reverse,norm,u,v]

private theorem at_last : reverse S (1,1,0) = (1,1,0) := by
  have b : (-1 : K) - 1 = 1 := by rw [←neg_add',one_add_one_eq_two,minus_two]
  simp [reverse,norm,u,v,one_add_one_eq_two,two,b]

private theorem central_word :
    (S.chart.flip * S.chart.root (-1,1,1) * S.chart.flip *
       S.chart.root (0,0,1) * S.chart.flip) (some (0,0,1)) = some (1,1,0) := by
  have j : shift S (0,0,1) (1,0,-1) = (1,0,0) := by simp [shift]
  have k : shift S (-1,1,1) (-1,-1,0) = (1,1,0) := by
    simp [shift]
    rw [←neg_add,one_add_one_eq_two,minus_two]
  simp [S.chart.flip_apply (show ((0,0,1) : Triple K) ≠ 0 by simp),
    S.chart.flip_apply (show ((1,0,0) : Triple K) ≠ 0 by simp),
    S.chart.flip_apply (show ((1,1,0) : Triple K) ≠ 0 by simp),
    flip_axis,j,at_first,k,at_last]

theorem unit_word [Finite K] : S.chart.Word := by
  have t : (-1,1,1) = S.chart.opposite (S.chart.reverse (0,0,1)) := by
    simp [flip_axis,opposite]
  obtain ⟨p,a,e⟩ := S.chart.affine_word (pair S) (by simp) t
  have k := congrArg Subtype.val e
  change S.chart.flip * S.chart.root (-1,1,1) * S.chart.flip *
    S.chart.root (0,0,1) * S.chart.flip = S.chart.root p * S.chart.torus a at k
  have r := congrArg (fun g : Perm (Option (Triple K)) => g (some 0)) k
  simp [S.chart.flip_apply (show ((-1,1,1) : Triple K) ≠ 0 by simp),at_opp] at r
  have h := central_word S
  rw [k] at h
  have b : high S a - 1 = 0 := by
    simpa [←r,shift,stretch,sub_eq_add_neg] using congrArg (fun z : Triple K => z.2.2) (Option.some.inj h)
  have d : a = 1 := Units.ext (high_injective S (by simpa using sub_eq_zero.mp b))
  exact ⟨(0,0,1),(-1,1,1),p,1,by rw [one_pow,←d]; exact e⟩

theorem simple [Finite K] : IsSimpleGroup (group S) :=
  S.chart.simple (pair S) orders (short_eq S) (regular_square S) (unit_word S)

end QIso.Supplement.Ree
