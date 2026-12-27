import Supplement.RankThree.Commute

/-!
# The conjugated opposite short root

In a split orthogonal space the positive and negative short
roots on the first two positions supply the extra generator.
Their conjugate fixes the third plane. It sends the first
negative vector to a vector with nonzero second positive component.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.RankThree
open Module Submodule Subgroup Isometry PolarPair
open Polar hiding step
open Recognition Trim FullDegree
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {C : Chart O 3} {i j k : Fin 3}
  {H : Subgroup (V ≃ₗ[K] V)} {g h : V ≃ₗ[K] V} {a b : K}

variable (s : PolarPair.Short O (E C 0) (E C 1) g)
  (u : g ∈ fullGroup O) (t : PolarPair.Short O (F C 0) (F C 1) h)
include s

theorem first_image : g (F C 0) = F C 0 + (-O.s.η) • E C 1 := by
  rw [s,Recognition.step,EF,if_pos rfl,EF,if_neg (by decide : (1 : Fin 3) ≠ 0),
    mul_zero,zero_smul,add_zero]

theorem second_image : g (F C 1) = F C 1 + (-1 : K) • E C 0 := by
  rw [s,Recognition.step,EF,if_neg (by decide : (0 : Fin 3) ≠ 1),zero_smul,
    EF,if_pos rfl,zero_add,mul_neg,PolarPair.cancel]

theorem fixed (i : Fin 3) : g (E C i) = E C i :=
  s.slide.fixes (EE _ _ _) (EE _ _ _)

include u t

theorem outside : O.B (E C 1) ((g*h*g⁻¹) (E C 0)) ≠ 0 := by
  have v := t.conj u
  have a : O.B (g (F C 0)) (E C 0) = 1 := by
    rw [←fixed s 0,u.1,FE,if_pos rfl]
  have b : O.B (g (F C 1)) (E C 0) = 0 := by
    rw [←fixed s 0,u.1,FE,if_neg (by decide : (1 : Fin 3) ≠ 0)]
  rw [v,Recognition.step,a,b,one_smul,mul_zero,zero_smul,add_zero,O.B.add,EE,
    zero_add,←fixed s 1,u.1,EF,if_pos rfl]
  exact neg_ne_zero.mpr (eta_ne O)

theorem new_direction (l : ContainsLinear C H) (m : g*h*g⁻¹ ∈ H) (v : h ∈ fullGroup O) :
    E C 1 ∈ growth H (singE C 2) := by
  let U := growth H (singE C 2)
  have a : F C 0 ∈ U := (l.positive (by decide : (2 : Fin 3) ≠ 0)).grows _
    (by rw [EF,if_neg (by decide : (2 : Fin 3) ≠ 0)])
  have p := t.conj u
  have i : O.B (g (F C 0)) (E C 2) = 0 := by
    rw [←fixed s 2,u.1,FE,if_neg (by decide : (0 : Fin 3) ≠ 2)]
  have j : O.B (g (F C 1)) (E C 2) = 0 := by
    rw [←fixed s 2,u.1,FE,if_neg (by decide : (1 : Fin 3) ≠ 2)]
  have w := grow_move a m ((fullGroup O).mul_mem ((fullGroup O).mul_mem u v)
    ((fullGroup O).inv_mem u)) (p.slide.fixes i j)
  have b : O.B (g (F C 0)) (F C 0) = 0 := by
    rw [first_image s,O.B.add_left,FF,O.B.scale_left,EF,if_neg (by decide : (1 : Fin 3) ≠ 0),
      mul_zero,zero_add]
  have k : O.B (g (F C 1)) (F C 0) = O.s.η := by
    rw [second_image s,O.B.add_left,FF,O.B.scale_left,EF,if_pos rfl,
      map_neg,map_one,neg_mul_neg,one_mul,zero_add]
  rw [p.slide.perp b,k,PolarPair.cancel,one_smul,first_image s] at w
  exact (U.smul_mem_iff (neg_ne_zero.mpr (eta_ne O))).mp
    ((U.add_mem_iff_right a).mp ((U.add_mem_iff_right a).mp w))

end QIso.Supplement.RankThree
