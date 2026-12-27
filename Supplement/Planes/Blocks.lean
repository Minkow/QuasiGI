import Supplement.Planes.Edges

/-!
# The two standard inclusions from SL(2) to SL(3)
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe v
variable {K G : Type v} [Field K] [Group G]

namespace A2
open _root_.Matrix
variable {i j k l : Fin 3}

def left (K : Type v) [Field K] : SL(2,K) →* SL(3,K) where
  toFun g := ⟨!![g.val 0 0,g.val 0 1,0;g.val 1 0,g.val 1 1,0;0,0,1],by
    have e := g.property
    rw [det_fin_two] at e
    simpa [det_fin_three] using e⟩
  map_one' := by
    apply Subtype.ext
    simp [Matrix.one_fin_three]
  map_mul' g h := by
    apply Subtype.ext
    simp [Matrix.mul_apply,Fin.sum_univ_two]

def right (K : Type v) [Field K] : SL(2,K) →* SL(3,K) where
  toFun g := ⟨!![1,0,0;0,g.val 0 0,g.val 0 1;0,g.val 1 0,g.val 1 1],by
    have e := g.property
    rw [det_fin_two] at e
    simpa [det_fin_three] using e⟩
  map_one' := by
    apply Subtype.ext
    simp [Matrix.one_fin_three]
  map_mul' g h := by
    apply Subtype.ext
    simp [Matrix.mul_apply,Fin.sum_univ_two]

open AxisMap

theorem left_x (t : K) : left K ((std K).X t) = BlockTest.move K left_ne t := by
  apply Subtype.ext
  rw [Matrix.eta_fin_three (BlockTest.move K left_ne t).val]
  simp [left,std,Axis.X,Axis.upper,BlockTest.move,transvection]

theorem left_y (t : K) : left K ((std K).Y t) = BlockTest.move K left_ne.symm t := by
  apply Subtype.ext
  rw [Matrix.eta_fin_three (BlockTest.move K left_ne.symm t).val]
  simp [left,std,Axis.Y,Axis.lower,BlockTest.move,transvection]

theorem right_x (t : K) : right K ((std K).X t) = BlockTest.move K right_ne t := by
  apply Subtype.ext
  rw [Matrix.eta_fin_three (BlockTest.move K right_ne t).val]
  simp [right,std,Axis.X,Axis.upper,BlockTest.move,transvection]

theorem right_y (t : K) : right K ((std K).Y t) = BlockTest.move K right_ne.symm t := by
  apply Subtype.ext
  rw [Matrix.eta_fin_three (BlockTest.move K right_ne.symm t).val]
  simp [right,std,Axis.Y,Axis.lower,BlockTest.move,transvection]

end A2

end QIso.Supplement.SimplyLaced
