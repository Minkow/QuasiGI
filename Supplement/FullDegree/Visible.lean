import Supplement.FullDegree.Orbit
import Supplement.ScalarCenter
import Supplement.ProjectiveLaw

/-!
# Visibility in the central quotient

A translation with a nonzero parameter cannot be scalar. Pull a
faithful permutation representation back through the center to
obtain a proper point stabilizer in the translation group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FullDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}

variable (P : Pair O)
local notation "R" => P.part.rest
variable [Finite V] [Finite K] (hi : PolarRange O)
include hi

theorem visible : ∃ g : group P, g.val ∉ Subgroup.center (Recognition.Derived O) := by
  letI : FiniteDimensional K R := Module.Finite.of_finite
  letI : Nontrivial R := finrank_pos_iff.mp
    (show 0 < finrank K R by have := hi.dim; have := P.rank; omega)
  obtain ⟨v,n⟩ := exists_ne (0 : R)
  obtain ⟨g,c,s⟩ := exists_param_range P hi v
  refine ⟨g,fun z => n ?_⟩
  obtain ⟨a,e⟩ := ((separated_range O hi).center_iff_scalar g.val).mp z
  have p := s.fixes P.uu (O.B.flip_zero (left P v))
  have u : a = 1 := smul_left_injective K (nz_u P)
    ((e P.u).symm.trans (p.trans (one_smul K _).symm))
  apply P.residual.B.reg
  intro w
  by_contra r
  have k := s.perp (left P w)
  rw [e,u,one_smul] at k
  have z := add_left_cancel (k.symm.trans (add_zero _).symm)
  exact (smul_ne_zero (mul_ne_zero ((map_ne_zero O.s.σ).mpr (eta_ne _)) r) (nz_u P)) z

omit hi in
theorem shell_bound (hi : 6 ≤ finrank K V) (h : ¬ Flat O ∨ (2 : K) ≠ 0) {X : Type w} [Finite X]
    (ρ : Projectivization (fullGroup O) →* Equiv.Perm X) (k : Function.Injective ρ) :
    ∃ P : Pair O, ∃ y : P.part.rest, y ≠ 0 ∧ Nat.card (Shell P.residual y) ≤ Nat.card X := by
  obtain ⟨P⟩ := PolarIndex.pair O (by omega)
  letI := Implementer.finiteLinear K V
  let π := QuotientGroup.mk' (Subgroup.center (Recognition.Derived O))
  letI := MulAction.compHom X (ρ.comp π)
  obtain ⟨x,s⟩ := Index.moved (X := X) (visible P (.inl (by omega))) (Index.faithful_quotient ρ k)
  obtain ⟨Z,_,_,c,χ,a⟩ := Index.find (class_two P) x s
  exact ⟨P,level P hi c χ (constant P (.inl (by omega)) h _) a⟩

end QIso.Supplement.FullDegree
