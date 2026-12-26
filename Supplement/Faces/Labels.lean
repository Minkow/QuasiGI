import Supplement.Faces.Maximal
import Supplement.Faces.Orbits

/-!
# Labeling the transported point action

Pull every point stabilizer back through the same quotient map.
The local subgroup argument produces a totally singular space.
With this choice of identification the stabilizer is exactly
the stabilizer of that space.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Faces
open Module Submodule Polar Isometry Recognition
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {U W L : Submodule K V} {x y z r : V}

variable {G : Type u} [Group G] {C D E : Cover (Recognition.Derived O) G}

structure Label (E C : Cover (Recognition.Derived O) G) (U : Submodule K V) : Prop where
  total : Totally O U
  size : finrank K U = 1 ∨ 2 * finrank K U ≤ finrank K V ∧ finrank K V ≤ 2 * finrank K U + 1
  at_point : ∃ X, (stab (polarAction C) X).comap E.π = hold O U

variable [Finite K] [Finite V] (hi : 5 ≤ finrank K V)
include hi

theorem label [Finite G] (E C : Cover (Recognition.Derived O) G) (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ U, Label E C U := by
  letI := Implementer.finiteLinear K V
  obtain ⟨P,_,_⟩ := spare O ⊥ (by rw [finrank_bot]; omega)
  have n : P.u ≠ 0 := fun t => one_ne_zero (P.vu.symm.trans (by rw [t,O.B.zero_right]))
  let X : PolarPoint O := Point.ofVec K n ⟨P.uu,P.qu⟩
  obtain ⟨U,m,s,h⟩ := local_singular (inside O)
    ((polar_local X hi C p).lift E.π E.onto E.central)
  refine ⟨U,s,?_,X,exact_stabilizer hi C E X s m h⟩
  letI : FiniteDimensional K U := Module.Finite.of_finite
  have b : finrank K U ≠ 0 := mt Submodule.finrank_eq_zero.mp m
  by_cases a : 2 * finrank K U + 2 ≤ finrank K V
  · left
    by_contra t
    have i := higher_index hi h s (by omega) (Or.inl a)
    rw [Subgroup.index_comap_of_surjective _ E.onto,(polar_transitive C hi).index X] at i
    exact i.false
  exact Or.inr ⟨s.small,by omega⟩

omit hi [Finite V] [Finite K] in
theorem Label.move (s : Label E C U) (a : Related O U L) :
    ∃ X, (stab (polarAction C) X).comap E.π = hold O L := by
  obtain ⟨X,t⟩ := s.at_point
  obtain ⟨g,rfl⟩ := a
  refine ⟨polarAction C (E.π g) X,?_⟩
  ext f
  have b := SetLike.ext_iff.mp t (g⁻¹*f*g)
  change (polarAction C (E.π (g⁻¹*f*g))) X = X ↔ push (g⁻¹*f*g) U = U at b
  rw [map_mul E.π,map_mul E.π,map_inv E.π,map_mul,map_mul,map_inv,Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply,push_mul,push_mul] at b
  refine ((polarAction C (E.π g)).symm_apply_eq.symm.trans b).trans ?_
  change push g⁻¹ (push f (push g U)) = U ↔ push f (push g U) = push g U
  constructor
  · intro m
    have k := congrArg (push g) m
    rwa [←push_mul,mul_inv_cancel,push_one] at k
  intro m
  rw [m,push_inv]

theorem Label.matches (s : Label E C U) (t : Label E D L) (a : Related O U L) :
    ∃ e, Matches (polarAction C) (polarAction D) e := by
  obtain ⟨X,h⟩ := s.move a
  obtain ⟨Y,k⟩ := t.at_point
  apply match_of_stab (polar_transitive C hi) (polar_transitive D hi) X Y
  exact Subgroup.comap_injective E.onto (h.trans k.symm)

end QIso.Supplement.Faces
