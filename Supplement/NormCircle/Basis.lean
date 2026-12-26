import Supplement.NormCircle.Algebra
import Supplement.BinaryForm.Orthogonal

/-!
# The anisotropic complement as a norm space

No prescribed field extension is required. Anisotropy of
the plane implies that its quadratic algebra is a field.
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

theorem basis [Finite V] (dim : finrank K V = 2) (h : ∀ x, O.s.σ x = x)
    (v : ∀ z, O.N z = 0 → z = 0) :
    ∃ (c d m : K) (i : Extension c d ≃ₗ[K] V), Anisotropic c d ∧
      ∀ z, O.N (i z) = m * norm c d z := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  haveI := finrank_pos_iff.mp (show 0 < finrank K V by omega)
  obtain ⟨x,b⟩ := exists_ne (0 : V)
  obtain ⟨a,c,d,m,_,_,k⟩ := BinaryForm.normalize dim h ⟨x,fun t => b (v x t)⟩
  let i := (components c d).trans a
  have r (z : Extension c d) : O.N (i z) = m * norm c d z := by
    rw [k,BinaryForm.refineForm,show i z = a (components c d z) from rfl,a.symm_apply_apply]
    rfl
  refine ⟨c,d,m,i,fun z u => ?_,r⟩
  exact i.map_eq_zero_iff.mp (v _ (by rw [r,u,mul_zero]))

end QIso.Supplement.NormCircle
