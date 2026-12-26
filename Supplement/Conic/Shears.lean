import Supplement.Conic.Coordinates

/-!
# Lifting both shear groups

A shear prescribes the change in the anisotropic coordinate.
Singularity determines the missing axial coefficient whenever
the opposite coordinate is nonzero. On the axis itself the
translation fixes the vector.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Conic
open Module Submodule Subgroup Polar Isometry PolarPair
open Recognition SmallRank Hyperbolic
open _root_.Matrix (SpecialLinearGroup)
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O}
  {F : Type v} [Field F] [Algebra K F]

namespace Data
variable (D : Data P F)

theorem nonzero {z : F} (h : z ≠ 0) : D.n z ≠ 0 := by
  intro t
  have e := D.norm z
  rw [t,map_zero] at e
  exact mul_ne_zero h (D.bar.map_ne_zero_iff.mpr h) e

variable {u w : V} {c : K} {g : V ≃ₗ[K] V}

include D in
theorem unique {x y : V} (a : Singular O u) (b : Singular O x) (s : Singular O y)
    (h : O.B u y ≠ 0) (e : x-y ∈ (K ∙ u : Submodule K V)) : x = y := by
  obtain ⟨t,d⟩ := mem_span_singleton.mp e
  have r := eq_sub_iff_add_eq.mp d
  have j := (null_iff _).mpr b
  rw [←r,D.polar,O.homogeneous,(null_iff _).mpr a,(null_iff _).mpr s,
    O.B.scale_left,O.twist,D.fixed,mul_zero,zero_add,zero_add] at j
  have n := (mul_eq_zero.mp ((mul_eq_zero.mp j).resolve_left D.tn)).resolve_right h
  simpa only [n,zero_smul,zero_add] using r.symm

include D in
theorem send {x y : V} (a : Singular O u) (b : Singular O x) (s : Singular O y)
    (h : O.B u y ≠ 0) (i : g ∈ fullGroup O) (l : Slide O u w c g)
    (j : y-x-O.B u x • w ∈ (K ∙ u : Submodule K V)) : g x = y := by
  apply D.unique a (b.image i) s h
  have k := l.offset (U := K ∙ u) (mem_span_singleton_self _) x
  simpa only [sub_sub_sub_cancel_right] using Submodule.sub_mem _ k j

theorem upper (i : g ∈ fullGroup O) (t : F) (l : Slide O P.u (D.off t) c g)
    (x y : F) : g (D.vec x y) = D.vec (x+t*y) y := by
  by_cases z : y = 0
  · subst y
    rw [mul_zero,add_zero]
    apply l.fixes
    · rw [D.left,D.origin]
    rw [vec,D.origin,zero_smul,add_zero,map_zero,mul_zero,map_zero,add_zero,
      O.B.scale,O.B.swap,D.first,map_zero,mul_zero,mul_zero]
  refine D.send ⟨P.uu,P.qu⟩ (D.cone _ _) (D.cone _ _) (by rw [D.left]; exact D.nonzero z) i l ?_
  have e : (x+t*y)*D.bar y = x*D.bar y + D.n y • t := by
    rw [add_mul,mul_assoc,D.norm,Algebra.smul_def,mul_comm t]
  rw [D.left,vec,vec,e,map_add D.off,map_smul D.off]
  exact mem_span_singleton.mpr ⟨D.p*D.n (x+t*y) - D.p*D.n x,by rw [sub_smul]; abel⟩

def down (t : F) := D.p⁻¹ • D.off (D.bar t)

theorem lower (i : g ∈ fullGroup O) (t : F) (l : Slide O P.v (D.down t) c g)
    (x y : F) : g (D.vec x y) = D.vec x (y+t*x) := by
  by_cases z : x = 0
  · subst x
    rw [mul_zero,add_zero]
    apply l.fixes
    · rw [D.right,D.origin,mul_zero]
    rw [vec,D.origin,mul_zero,zero_smul,zero_add,zero_mul,map_zero,add_zero,
      O.B.scale,O.B.swap,down,O.B.scale,D.second,mul_zero,map_zero,mul_zero,mul_zero]
  refine D.send ⟨P.vv,P.qv⟩ (D.cone _ _) (D.cone _ _)
    (by rw [D.right]; exact mul_ne_zero D.pn (D.nonzero z)) i l ?_
  have e : x*D.bar (y+t*x) = x*D.bar y + D.n x • D.bar t := by
    rw [map_add,D.product,mul_add,mul_left_comm,D.norm,Algebra.smul_def,mul_comm (D.bar t)]
  rw [D.right,vec,vec,e,map_add D.off,map_smul D.off,down,smul_smul,
    mul_right_comm D.p (D.n x) D.p⁻¹,mul_inv_cancel₀ D.pn,one_mul]
  exact mem_span_singleton.mpr ⟨D.n (y+t*x) - D.n y,by rw [sub_smul]; abel⟩

end Data
end QIso.Supplement.Conic
