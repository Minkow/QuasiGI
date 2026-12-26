import Supplement.Conic.Line
import Supplement.Unital.Pair
import Supplement.Conic.Plane
import Supplement.FixedPair.Second

/-!
# Two generators in dimension four

A single hyperbolic pair gives a special linear cover over a
quadratic extension. The two-pair argument uses the fixed field.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.NormCircle
open Module Subgroup
universe v
variable {K : Type v} [Field K] {c d : K}

open Polar Isometry
variable {V : Type v} [AddCommGroup V] [Module K V] {O : Model K V}
open PolarPair SmallRank Trim Recognition
variable [Finite V] [Finite K]
variable {T : Type v} [Group T] [IsSimpleGroup T]

theorem one_pair (dim : finrank K V = 4) (q : ¬ Nonempty (Chart O 2))
    (e : T ≃* Projectivization (fullGroup O)) : SLImage T := by
  have i : ∀ x : K, O.s.σ x = x := by
    intro x
    by_contra y
    exact q (LowPolar.full_chart (Or.inl ⟨x,y⟩) 2 (by omega))
  obtain ⟨n,A,v,t⟩ := maximal_chart O
  have l := A.rank
  have a : n ≠ 2 := by intro k; subst n; exact q ⟨A⟩
  have j : n = 1 := by omega
  subst n
  exact Conic.nonsplit A dim t i e

theorem four (dim : finrank K V = 4) (r : FixedPair.Enough O.s)
    (e : T ≃* Projectivization (fullGroup O)) :
    ∃ x y : T, Subgroup.closure {x,y} = ⊤ := by
  by_cases q : Nonempty (Chart O 2)
  · exact FixedPair.four q.some dim r e
  exact (one_pair dim q e).pair

theorem small (lo : 3 ≤ finrank K V) (hi : finrank K V ≤ 6)
    (r : finrank K V = 3 ∨ FixedPair.Enough O.s)
    (e : T ≃* Projectivization (fullGroup O)) :
    ∃ x y : T, Subgroup.closure {x,y} = ⊤ := by
  rcases lo.eq_or_lt with d|d
  · by_cases t : Hyperbolic.Twisted O.s
    · exact (Unital.choose d.symm t).some.generators e
    have f : ∀ z, O.s.σ z = z := fun z => Classical.byContradiction (fun b => t ⟨z,b⟩)
    exact (Conic.line d.symm f e).pair
  have r := r.resolve_left (by omega)
  by_cases v : finrank K V = 4
  · exact four v r e
  exact FixedPair.pair (by omega) hi r e

end QIso.Supplement.NormCircle
