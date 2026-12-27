import Supplement.Ree.Action

/-!
# Conjugation on the abelian subgroup with first coordinate zero

The first coordinate shears the last by a multiple of the
middle coordinate. This single identity controls both the
restriction of automorphisms and the permutation degree.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Ree
open Equiv Perm Subgroup Ovoid
universe v
variable {K : Type v} [Field K] [CharP K 3]
variable (S : Twist K)

def plane (y z : K) : group S := S.chart.U (0,y,z)

theorem plane_mul (y z b c : K) :
    plane S y z * plane S b c = plane S (y+b) (z+c) := by
  rw [plane,plane,plane,U_mul,chart_shift]
  simp [shift,add_comm]

theorem plane_factor (y z : K) : plane S y z = plane S y 0 * plane S 0 z := by
  rw [plane_mul,zero_add,add_zero]

theorem plane_injective {y z b c : K} (e : plane S y z = plane S b c) : y = b ∧ z = c :=
  Prod.mk.inj (Prod.mk.inj (S.chart.U_injective e)).2

@[simp] theorem plane_zero : plane S 0 0 = 1 := S.chart.U_zero

theorem shear (p : Triple K) (y z : K) :
    S.chart.U p * plane S y z * (S.chart.U p)⁻¹ = plane S y (z+p.1*y) := by
  rw [mul_inv_eq_iff_eq_mul,plane,plane,U_mul,U_mul,chart_shift,chart_shift]
  simp only [shift,map_zero,middle_zero,mul_zero,zero_mul,zero_add,add_zero,Prod.mk.injEq,
    S.chart.U_injective.eq_iff]
  refine ⟨trivial,add_comm ..,?_⟩
  apply sub_eq_zero.mp
  ring_nf
  simp [three]

theorem dilate (a : Kˣ) (y z : K) :
    S.chart.D a * plane S y z * (S.chart.D a)⁻¹ = plane S (middle S a*y) (high S a*z) := by
  simp [plane,D_move,stretch]

theorem reflected (p : Triple K)
    (h : S.chart.D (-1) * S.chart.U p * (S.chart.D (-1))⁻¹ = S.chart.U p) :
    p.1 = 0 ∧ p.2.2 = 0 := by
  rw [D_move,chart_stretch,S.chart.U_injective.eq_iff] at h
  have e := congrArg Prod.fst h
  have d := congrArg (fun x => x.2.2) h
  simp [stretch] at e d
  exact ⟨self_neg e.symm,self_neg d.symm⟩

end QIso.Supplement.Ree
