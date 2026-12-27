import Supplement.Suzuki.Action

/-!
# Automorphisms fixing the split torus

The image of the first unit determines the entire restriction by
scaling and squaring. A nonzero central component in this image
would make the second weight additive.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Suzuki
open Equiv Perm Subgroup Ovoid
universe v
variable {K : Type v} [Field K] [CharP K 2]
variable (S : Twist K)

structure Fixed (f : MulAut (group S)) : Prop where
  roots : ∀ p, ∃ q, S.chart.U q = f (S.chart.U p)
  torus : ∀ t, f (S.chart.D t) = S.chart.D t

namespace Fixed
variable {S} {f : MulAut (group S)} (h : Fixed S f) {a b : K}

include h

theorem line (e : f (S.chart.U (1,0)) = S.chart.U (a,b)) (x : K) :
    f (S.chart.U (x,0)) = S.chart.U (a*x,wt S x*b) := by
  by_cases z : x = 0
  · subst x
    rw [wt_zero,zero_mul,mul_zero,show ((0,0) : K × K) = 0 from rfl,U_zero,map_one]
  let t := Units.mk0 x z
  have d := congrArg f (S.chart.D_move t (1,0))
  rw [map_mul,map_inv,map_mul,h.torus,e,D_move] at d
  simpa [stretch,t,mul_comm x a] using d.symm

theorem center [Finite K] (e : f (S.chart.U (1,0)) = S.chart.U (a,b)) (y : K) :
    f (S.chart.U (0,y)) = S.chart.U (0,wt S a*y) := by
  obtain ⟨x,rfl⟩ := wt_onto S y
  have d := congrArg f (U_square S (x,0))
  rw [map_mul,h.line e,U_square] at d
  simpa using d.symm

theorem chart [Finite K] (e : f (S.chart.U (1,0)) = S.chart.U (a,b)) (x y : K) :
    f (S.chart.U (x,y)) = S.chart.U (a*x,wt S x*b+wt S a*y) := by
  have d := congrArg f (S.chart.U_mul (x,0) (0,y))
  rw [map_mul,h.line e,h.center e,U_mul] at d
  simpa [shift] using d.symm

theorem central_zero [Finite K] (e : f (S.chart.U (1,0)) = S.chart.U (a,b)) : b = 0 := by
  by_contra n
  apply wt_not_add S
  intro x y
  have d := congrArg f (S.chart.U_mul (x,0) (y,0))
  rw [map_mul,h.line e,h.line e,U_mul] at d
  simp only [chart_shift,shift,zero_add,h.chart e,map_mul] at d
  have j := congrArg Prod.snd (S.chart.U_injective d)
  apply mul_right_cancel₀ n
  rw [add_mul]
  apply add_right_cancel (b := wt S a * (S.σ x*y))
  refine j.symm.trans ?_
  simp only [wt]
  ring

theorem scalar [Finite K] : ∃ t, ∀ p, f (S.chart.U p) = S.chart.D t * S.chart.U p * (S.chart.D t)⁻¹ := by
  obtain ⟨⟨a,b⟩,j⟩ := h.roots (1,0)
  have z := h.central_zero j.symm
  subst b
  have n : a ≠ 0 := by
    intro k
    have y : f (S.chart.U (1,0)) = f (S.chart.U 0) := by
      rw [←j,k,show ((0,0) : K × K) = 0 from rfl,U_zero,map_one]
    have u := S.chart.U_injective (f.injective y)
    exact one_ne_zero (congrArg Prod.fst u)
  refine ⟨Units.mk0 a n,?_⟩
  rintro ⟨x,y⟩
  rw [D_move,h.chart j.symm]
  simp [stretch]

end Fixed

theorem rigid [Finite K] : (action S).Rigid (orders (K := K)) := by
  intro f
  have h : Fixed S f.val.val := by
    refine ⟨fun p => ?_,fun a => ?_⟩
    · exact Unital.image f.val ((action S).mem p)
    exact f.property _ ((action S).torus_mem _ a)
  exact h.scalar

end QIso.Supplement.Suzuki
