import Supplement.Ree.Layers

/-!
# Two generators for the Ree permutation group

A diagonal generator and the reciprocal map translated by one
in the first coordinate suffice. The torus generates the first
layer, quotients of opposite products give the middle layer,
and cubes give the last.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Ree
open Equiv Perm Subgroup Ovoid
universe v
variable {K : Type v} [Field K] [CharP K 3]
variable (S : Twist K)

variable [Finite K] {S} {H : Subgroup (group S)}

theorem center (l : ∀ x, ∃ b, Lift H x b) (z : K) : S.chart.U (0,0,z) ∈ H := by
  obtain ⟨x,t⟩ := high_surjective S (-z)
  obtain ⟨b,c,m⟩ := l x
  have k := H.mul_mem (H.mul_mem m m) m
  rw [U_cube] at k
  simpa [t] using k

theorem fill (dil : ∀ a, S.chart.D a ∈ H) (l : ∀ x, ∃ b, Lift H x b)
    (p : Triple K) : S.chart.U p ∈ H := by
  obtain ⟨x,y,z⟩ := p
  obtain ⟨c,m⟩ := Lift.all dil l x y
  have r := H.mul_mem m (center l (z-c))
  rw [U_mul,chart_shift] at r
  simpa [shift] using r

theorem generators (S : Twist K) : ∃ g h : group S, closure {g,h} = ⊤ := by
  obtain ⟨x,n,e,_⟩ := outside S 1
  let a := Units.mk0 x n
  apply S.chart.generate a (1,0,0)
  intro H d m
  apply fill d
  apply Lift.first d m
  change x*(-1) + 1 ≠ 0
  rw [mul_neg_one,add_comm,←sub_eq_add_neg]
  exact sub_ne_zero.mpr e.symm

end QIso.Supplement.Ree
