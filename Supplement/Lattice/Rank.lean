import Supplement.Lattice.Branch
import Supplement.Lattice.Ramp

/-!
# The fork has rank between six and eight

On the reversed stem of length m put weights 6m down to 6.
The remaining three weights are 3m, 4m and 2m. The resulting
norm is at most 6m(6-m), so positive definiteness bounds m.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SimplyLaced
open Finset
universe u v
variable {I : Type u}

namespace Shape
variable {P : Form I} (F : Shape P)

def side := (3:ℤ) • simple F.b + (4:ℤ) • simple F.c + (2:ℤ) • simple F.d

theorem side_norm (o : P.Obtuse) : P.B F.side F.side = 42 := by
  have b := (F.fork o).bc
  have d := (F.fork o).bd
  change P.B (simple F.b) (simple F.c) = 0 at b
  change P.B (simple F.b) (simple F.d) = 0 at d
  have t : P.B (simple F.c) (simple F.d) = -1 := F.cd
  simp only [side,map_add,map_zsmul,AddMonoidHom.add_apply,AddMonoidHom.smul_apply,
    P.symm (simple F.c) (simple F.b),P.symm (simple F.d) (simple F.b),
    P.symm (simple F.d) (simple F.c),P.base,b,d,t]
  norm_num

theorem side_pos : 0 < F.side F.b := by
  have u := (List.nodup_cons.mp F.short.1).1
  have p : F.b ≠ F.c := fun g => u (by rw [g]; simp)
  have q : F.b ≠ F.d := fun g => u (by rw [g]; simp)
  simp [side,simple_other p,simple_other q]

abbrev back := F.a::F.arm.reverse

theorem reversed : F.stem.reverse = F.back := by simp [back,stem]

theorem contact (o : P.Obtuse) :
    P.B (ramp F.back) F.side ≤ -7 * (F.back.length:ℤ) := by
  have k := (List.nodup_append.mp F.nodup).2.2
  have f : ∀ z ∈ [F.b,F.c,F.d], z ∉ F.back := by
    intro z h m
    rw [←F.reversed,List.mem_reverse] at m
    exact k z m z h rfl
  have b := P.ramp_contact o (fun h => f _ List.mem_cons_self (List.mem_cons_of_mem F.a h))
    (P.edge_symm F.ab)
  have c := P.ramp_contact o (fun h => f F.c (by simp) (List.mem_cons_of_mem F.a h))
    (P.edge_symm F.ac)
  have d := P.ramp_outside o (f F.d (by simp))
  rw [side,map_add,map_add,map_zsmul,map_zsmul,map_zsmul,P.symm _ (simple F.b),
    P.symm _ (simple F.c),P.symm _ (simple F.d)]
  simp only [zsmul_eq_mul,Int.cast_id]
  unfold back at *
  omega

theorem short_stem (o : P.Obtuse) : F.back.length < 6 := by
  let m : ℤ := F.back.length
  let r := ramp F.back
  have p : 0 < m := by simp [m,back]; omega
  have n : F.back.Nodup := by rw [←F.reversed]; exact List.nodup_reverse.mpr F.nodup.of_append_left
  have c : F.back.IsChain P.Edge := by
    rw [←F.reversed]
    exact List.isChain_reverse.mpr (F.stem_path.imp fun _ _ g => P.edge_symm g)
  have b : P.B r r ≤ m*(m+1) := P.ramp_norm o n c
  have e : (6:ℤ) • r + m • F.side ≠ 0 := by
    intro f
    have a := congrFun f F.b
    rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,Pi.zero_apply] at a
    simp only [zsmul_eq_mul,Int.cast_id] at a
    have g : 0 ≤ r F.b := ramp_nonneg _ _
    have h := mul_pos p F.side_pos
    omega
  have h := P.positive _ e
  rw [P.norm_scale_add] at h
  simp only [map_zsmul,AddMonoidHom.smul_apply,F.side_norm o] at h
  simp only [zsmul_eq_mul,Int.cast_id] at h
  have t : m*P.B r F.side ≤ m*(-7*m) :=
    mul_le_mul_of_nonneg_left (F.contact o) p.le
  have g : m < 6 := by
    by_contra! x
    linarith only [b,h,t,mul_le_mul_of_nonneg_left x p.le]
  dsimp only [m] at g
  exact_mod_cast g

include F in
theorem range [Fintype I] (o : P.Obtuse) : 6 ≤ Nat.card I ∧ Nat.card I ≤ 8 := by
  have k := F.short_stem o
  simp only [back,arm,List.length_reverse,List.length_cons] at k
  rw [F.rank]
  omega

end Shape

end QIso.Supplement.SimplyLaced
