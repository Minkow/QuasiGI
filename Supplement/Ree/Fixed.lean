import Supplement.Ree.Conjugation

/-!
# Restrictions on a torus-centralizing automorphism

The involution in the torus identifies the pure middle subgroup.
Cubes determine the last weight, and conjugation on the middle
subgroup then determines its weight.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Ree
open Equiv Perm Subgroup Ovoid
universe v
variable {K : Type v} [Field K] [CharP K 3]
variable (S : Twist K)

structure Fixed (f : MulAut (group S)) : Prop where
  roots : ∀ p, ∃ q, S.chart.U q = f (S.chart.U p)
  torus : ∀ t, f (S.chart.D t) = S.chart.D t

namespace Fixed
variable {S} {f : MulAut (group S)} (h : Fixed S f) {a b c : K}

include h

theorem line (e : f (S.chart.U (1,0,0)) = S.chart.U (a,b,c)) (x : K) :
    f (S.chart.U (x,0,0)) = S.chart.U (a*x,middle S x*b,high S x*c) := by
  by_cases z : x = 0
  · subst x
    simp only [middle_zero,high_zero,zero_mul,mul_zero]
    change f (S.chart.U 0) = S.chart.U 0
    rw [U_zero,map_one]
  let t := Units.mk0 x z
  have d := congrArg f (S.chart.D_move t (1,0,0))
  rw [map_mul,map_inv,map_mul,h.torus,e,D_move] at d
  simpa [stretch,t,mul_comm x a] using d.symm

theorem pure (y : K) : ∃ t, f (plane S y 0) = plane S t 0 := by
  obtain ⟨p,k⟩ := h.roots (0,y,0)
  have j : f (plane S y 0) = S.chart.U p := k.symm
  have r := congrArg f (dilate S (-1) y 0)
  simp only [map_mul,map_inv,h.torus,j,Units.val_neg,Units.val_one,middle_neg,middle_one,
    one_mul,mul_zero] at r
  obtain ⟨x,z⟩ := reflected S p r
  exact ⟨p.2.1,j.trans (congrArg S.chart.U (Prod.ext x (Prod.ext rfl z)))⟩

variable [Finite K]

theorem last (e : f (S.chart.U (1,0,0)) = S.chart.U (a,b,c)) (z : K) :
    f (plane S 0 z) = plane S 0 (high S a*z) := by
  obtain ⟨x,r⟩ := high_surjective S (-z)
  have j := congrArg f (U_cube S (x,0,0))
  rw [map_mul,map_mul,h.line e,U_cube] at j
  simpa [r,plane] using j.symm

theorem nonzero (e : f (S.chart.U (1,0,0)) = S.chart.U (a,b,c)) : a ≠ 0 := by
  intro z
  have r := h.last e 1
  rw [z,high_zero,zero_mul,plane_zero,←map_one f] at r
  have k := f.injective r
  rw [←plane_zero S] at k
  exact one_ne_zero (plane_injective S k).2

theorem second (e : f (S.chart.U (1,0,0)) = S.chart.U (a,b,c)) (y : K) :
    f (plane S y 0) = plane S (middle S a*y) 0 := by
  obtain ⟨t,k⟩ := h.pure y
  have r := congrArg f (shear S (1,0,0) y 0)
  dsimp only at r
  rw [one_mul,zero_add,map_mul,map_mul,map_inv,e,k,shear,zero_add,plane_factor S y y,
    map_mul,k,h.last e,plane_mul,zero_add,add_zero] at r
  have j : a*t = high S a*y := (plane_injective S r).2
  rw [k,show t = middle S a*y from mul_left_cancel₀ (h.nonzero e) (by
    rw [j,high,middle]
    ring)]

theorem plane_map (e : f (S.chart.U (1,0,0)) = S.chart.U (a,b,c)) (y z : K) :
    f (plane S y z) = plane S (middle S a*y) (high S a*z) := by
  rw [plane_factor,map_mul,h.second e,h.last e,←plane_factor]

end Fixed

end QIso.Supplement.Ree
