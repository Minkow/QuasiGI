import Supplement.RootTrace.Block

/-!
# Building the three-coordinate action

Only the last coordinate has to survive. Each commutator
formula specifies the shear on its own coordinate and each
acting element centralizes the other two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open Multiplicative

variable [Algebra F K]
namespace TraceRoots

def of_three (f : K → G) (g z : F → G)
    (a : SumLaw f) (b : SumLaw g) (c : SumLaw z)
    (fg : ∀ x y, Commute (f x) (g y)) (fz : ∀ x y, Commute (f x) (z y))
    (gz : ∀ x y, Commute (g x) (z y)) (n : z 1 ≠ 1)
    (s : ∀ u : K, ∃ d : G, (∀ x, ⁅d,f x⁆ = z (Algebra.trace F K (u*x))) ∧
      (∀ y, Commute d (g y)) ∧ ∀ t, Commute d (z t))
    (l : ∀ u : F, ∃ d : G, (∀ x, Commute d (f x)) ∧
      (∀ y, ⁅d,g y⁆ = z (u*y)) ∧ ∀ t, Commute d (z t))
    (k : ∀ u : Fˣ, ∃ d : G, (∀ x, MulAut.conj d (f x) = f x) ∧
      (∀ y, MulAut.conj d (g y) = g (↑u⁻¹*y)) ∧ ∀ t, MulAut.conj d (z t) = z (u*t)) :
    TraceRoots K F G where
  block := ((a.pair b fg).pair c fun p t => (fz p.1 t).mul_left (gz p.2 t)).block
  nonzero := by
    change f 0 * g 0 * z 1 ≠ 1
    rwa [a.zero,b.zero,one_mul,one_mul]
  short := by
    intro u
    obtain ⟨d,r,h,j⟩ := s u
    refine ⟨d,?_⟩
    intro x y t
    change MulAut.conj d (f x * g y * z t) = f x * g y * z (t+_)
    rw [map_mul,map_mul,SumLaw.conj (r x) (fz _ _),
      show MulAut.conj d (g y) = g y from (h y).mul_inv_cancel,
      show MulAut.conj d (z t) = z t from (j t).mul_inv_cancel,
      add_comm,c _ _,mul_assoc (f x),(gz y _).symm.eq,←mul_assoc (f x),mul_assoc (f x * g y)]
  long := by
    intro u
    obtain ⟨d,r,h,j⟩ := l u
    refine ⟨d,?_⟩
    intro x y t
    change MulAut.conj d (f x * g y * z t) = f x * g y * z (t+_)
    rw [map_mul,map_mul,SumLaw.conj (h y) (gz _ _),
      show MulAut.conj d (f x) = f x from (r x).mul_inv_cancel,
      show MulAut.conj d (z t) = z t from (j t).mul_inv_cancel,
      add_comm,c _ _,←mul_assoc (f x),mul_assoc (f x * g y)]
  diagonal := by
    intro u
    obtain ⟨d,r,h,j⟩ := k u
    refine ⟨d,?_⟩
    intro x y t
    change MulAut.conj d (f x * g y * z t) = f x * g (↑u⁻¹*y) * z (u*t)
    rw [map_mul,map_mul,r,h,j]

end TraceRoots

end QIso.Supplement.Hexagon
