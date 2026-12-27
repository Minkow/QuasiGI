import Supplement.ScalarCenter
import Supplement.FullTransport

/-!
# The additive centralizer on a natural module

Fixing every line forces even an additive map to be scalar as soon
as the dimension is at least two. This handles the discrepancies
in projective matching without choosing a division ring of operators.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.ExactLift
open Subgroup Module Submodule Twins Moving
universe u v w i j

variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {T : Subgroup (V ≃ₗ[K] V)}

theorem additive_scalar [FiniteDimensional K V] (h : 1 < finrank K V) (F : V →+ V)
    (l : ∀ x, ∃ a : K, F x = a • x) : ∃ a : K, ∀ x, F x = a • x := by
  refine scalar_of_lines K F (fun a x => ?_) l
  by_cases n : x = 0
  · rw [n,smul_zero,map_zero,smul_zero]
  obtain ⟨y,m⟩ : ∃ y, y ∉ (K ∙ x : Submodule K V) := by
    by_contra! e
    have q : (K ∙ x : Submodule K V) = ⊤ := top_unique (fun y _ => e y)
    have t := finrank_span_singleton (K := K) n
    rw [q,finrank_top] at t
    omega
  obtain ⟨f,u,p⟩ := LinearMap.exists_extend_of_notMem (0 : (K ∙ x : Submodule K V) →ₗ[K] K) m 1
  have b : f x = 0 := DFunLike.congr_fun u ⟨x,mem_span_singleton_self _⟩
  obtain ⟨c,e⟩ := l y
  have r (k : K) : F (k • x) = c • k • x := by
    obtain ⟨d,t⟩ := l (y + k • x)
    rw [map_add,e] at t
    have v := congrArg f t
    obtain ⟨w,z⟩ := l (k • x)
    have o : c = d := by simpa only [z,map_add,map_smul,p,b,smul_eq_mul,mul_zero,
      mul_one,add_zero] using v
    rw [←o,smul_add] at t
    exact add_left_cancel t
  have s : F x = c • x := by simpa using r 1
  rw [r,s,smul_comm]

theorem commutant [FiniteDimensional K V] (h : 1 < finrank K V)
    (b : Separates T) (F : V →+ V) (u : ∀ g ∈ T, ∀ x, F (g x) = g (F x)) :
    ∃ a : K, ∀ x, F x = a • x := by
  apply additive_scalar h F
  intro x
  by_cases n : x = 0
  · exact ⟨0,by rw [n,map_zero,zero_smul]⟩
  have m : F x ∈ (K ∙ x : Submodule K V) := by
    by_contra e
    obtain ⟨g,k,p,q⟩ := b x n _ e
    exact q ((u g k x).symm.trans (congrArg F p))
  obtain ⟨a,t⟩ := mem_span_singleton.mp m
  exact ⟨a,t.symm⟩

section
variable {G : Type u} [Group G] {W : Type v} [AddCommGroup W]
  {p : ℕ} {σ : G →* AddAut W} [Finite W] (M : MatrixImage p σ)

theorem scalar (z : AddAut W) (m : commuteOn σ z) :
    ∃ a : M.K, ∀ x, z x = a • x := by
  have d := M.degree
  letI : FiniteDimensional M.K W := Module.Finite.of_finite
  apply commutant (by omega : 1 < finrank M.K W)
    (M.kind.separates (by omega)) z.toAddMonoidHom
  intro g k x
  rw [←M.image] at k
  obtain ⟨a,rfl⟩ := k
  have t := DFunLike.congr_fun (m a).eq x
  rw [←M.forget] at t
  exact t

include M in
theorem commutative : Twins.commutative σ := by
  intro z w r s
  obtain ⟨a,e⟩ := scalar M z r
  obtain ⟨b,f⟩ := scalar M w s
  apply AddEquiv.ext
  intro x
  change z (w x) = w (z x)
  rw [e,f,e,f,smul_comm]

end

end QIso.Supplement.ExactLift
