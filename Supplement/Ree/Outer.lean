import Supplement.Ree.Fixed
import Supplement.Ree.Simple

/-!
# No extra terms on the first root coordinate

The product above one and minus one eliminates the middle
component. The last component would give an additive map
with the highest weight.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Ree
open Equiv Perm Subgroup Ovoid
universe v
variable {K : Type v} [Field K] [CharP K 3]
variable (S : Twist K)

namespace Fixed
variable {S} {f : MulAut (group S)} (h : Fixed S f) {a b c : K} [Finite K]
include h

theorem middle_zero (e : f (S.chart.U (1,0,0)) = S.chart.U (a,b,c)) : b = 0 := by
  have l : S.chart.U (1,0,0) * S.chart.U (-1,0,0) = plane S (-1) 1 := by
    rw [U_mul,chart_shift]
    simp [shift,plane]
  have j := congrArg f l
  rw [map_mul,h.line e (-1),e,h.plane_map e,U_mul,chart_shift] at j
  have t := congrArg (fun p => p.2.1) (S.chart.U_injective j)
  simp [shift,middle] at t
  apply self_neg
  linear_combination t

theorem chart (e : f (S.chart.U (1,0,0)) = S.chart.U (a,0,c)) (x y z : K) :
    f (S.chart.U (x,y,z)) = S.chart.U (a*x,middle S a*y,high S a*z+high S x*c) := by
  have l : S.chart.U (x,y,z) = S.chart.U (x,0,0) * plane S y (z+y*x) := by
    rw [plane,U_mul,chart_shift]
    simp [shift]
  rw [l,map_mul,h.line e,h.plane_map e,plane,U_mul,chart_shift]
  simp only [shift,middle,high,zero_mul,mul_zero,add_zero,zero_add,
    sub_zero,S.chart.U_injective.eq_iff,Prod.mk.injEq]
  exact ⟨trivial,trivial,by ring⟩

theorem last_zero (e : f (S.chart.U (1,0,0)) = S.chart.U (a,0,c)) : c = 0 := by
  by_contra n
  apply high_not_add S
  intro x y
  have j := congrArg f (S.chart.U_mul (y,0,0) (x,0,0))
  rw [map_mul,h.chart e,h.chart e,U_mul,chart_shift,chart_shift] at j
  simp only [shift,h.chart e] at j
  have d := congrArg (fun p => p.2.2) (S.chart.U_injective j)
  apply mul_right_cancel₀ n
  simp only [middle,high,map_mul] at d
  unfold high
  linear_combination -d

theorem scalar : ∃ s, ∀ p, f (S.chart.U p) = S.chart.D s * S.chart.U p * (S.chart.D s)⁻¹ := by
  obtain ⟨⟨a,b,c⟩,j⟩ := h.roots (1,0,0)
  have y := h.middle_zero j.symm
  subst b
  have z := h.last_zero j.symm
  subst c
  refine ⟨Units.mk0 a (h.nonzero j.symm),?_⟩
  rintro ⟨x,y,z⟩
  rw [D_move,h.chart j.symm]
  simp [stretch]

end Fixed

variable [Finite K]

theorem rigid : (action S).Rigid (orders (K := K)) := by
  intro f
  have h : Fixed S f.val.val := by
    refine ⟨fun p => ?_,fun a => ?_⟩
    · exact Unital.image f.val ((action S).mem p)
    exact f.property _ ((action S).torus_mem _ a)
  exact h.scalar

theorem solvable : IsSolvable (Factors.Out (group S)) := by
  letI := simple S
  exact (action S).solvable orders (rigid S)

theorem bound : Nat.card (MulAut (group S)) ≤ Nat.card K ^ 8 := by
  letI := simple S
  apply ((action S).automorphisms orders (rigid S)).trans
  rw [Nat.card_prod,Nat.card_prod,Nat.card_units,←sq (Nat.card K-1),←mul_pow,
    show 8 = 4*2 from rfl,pow_mul]
  apply Nat.pow_le_pow_left
  have e := Nat.sub_add_cancel (Nat.card_pos (α := K))
  have m : Nat.card K ≤ Nat.card K^3 := Nat.le_self_pow (by decide) _
  nlinarith [congrArg (fun n => (1 + Nat.card K*(Nat.card K*Nat.card K))*n) e]

end QIso.Supplement.Ree
