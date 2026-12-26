import Supplement.CommutingProduct

/-!
# Coefficients of a linear endomorphism

Fix a basis for the left multipliers. Independence over the
commuting right multipliers gives uniqueness. Equality of
dimensions gives existence.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Matrix
open Module
universe v w
variable {K : Type w} [Field K] {R : Type v} [Ring R] [Algebra K R]

variable [Finite R] [Nontrivial R]
open Finset
variable {I : Type} [Fintype I]

def expansion (a : Basis I K R) : (I → R) →ₗ[K] End K R where
  toFun c := ∑ i, Algebra.lmul K R (a i) * LinearMap.mulRight K (c i)
  map_add' c d := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sum_apply,Module.End.mul_apply,LinearMap.mulRight_apply,
      Pi.add_apply,mul_add,map_add,sum_add_distrib,LinearMap.add_apply]
  map_smul' k c := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sum_apply,Module.End.mul_apply,LinearMap.mulRight_apply,
      Pi.smul_apply,mul_smul_comm,map_smul,LinearMap.smul_apply,smul_sum,RingHom.id_apply]

omit [Finite R] [Nontrivial R] in
theorem expansion_eval (a : Basis I K R) (c : I → R) (x : R) :
    expansion a c x = ∑ i, a i * (x * c i) := by
  change (∑ i, Algebra.lmul K R (a i) * LinearMap.mulRight K (c i)) x = _
  rw [LinearMap.sum_apply]
  rfl

theorem expansion_bijective (s : Simple R) (z : Central K R) (a : Basis I K R) :
    Function.Bijective (expansion a) := by
  letI : FiniteDimensional K R := Module.Finite.of_finite
  have inj : Function.Injective (expansion a) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro c h
    have t (x : R) (i : I) : Algebra.lmul K R x * LinearMap.mulRight K (c i) =
        LinearMap.mulRight K (c i) * Algebra.lmul K R x :=
      LinearMap.ext (fun y => (mul_assoc x y (c i)).symm)
    funext i
    have b := independent_columns s z (Algebra.lmul K R).toRingHom a
      (fun j => LinearMap.mulRight K (c j)) t h i
    simpa only [LinearMap.mulRight_apply,one_mul,LinearMap.zero_apply] using
      DFunLike.congr_fun b 1
  refine ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp inj⟩
  rw [finrank_pi_fintype,finrank_linearMap K K,sum_const,card_univ,smul_eq_mul,
    finrank_eq_card_basis a]

end QIso.Supplement.Matrix
