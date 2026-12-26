import Supplement.BinaryForm.Orthogonal
import Supplement.SplitFour.Conclusion
import Supplement.LowPolar.Partners
import Supplement.RankOne.Plane
import Supplement.RankOne.Small
import Supplement.LinearQuotient.Presentation

/-!
# Endpoints of the classical reduction

A nonabelian projectivization requires two dimensions. A plane
with a nonabelian simple projectivization is covered by a special
linear group, with the smallest fields excluded by solvability.
Outside the linear covers there are just two possible polar
shapes below dimension five.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LowPolar
open Module Submodule Polar Isometry
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V]
open Subgroup Overlap
variable {O : Model K V} {n : ℕ}
  {T : Type v} [Group T]

variable {J : Subgroup (V ≃ₗ[K] V)}

omit [Finite K] in
theorem minimum (e : T ≃* Projectivization J) (na : Diagonal.Nonabelian T) :
    2 ≤ finrank K V := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  by_contra! l
  refine BinaryForm.no_nonabelian e ?_ na
  intro g _ h _
  ext x
  by_cases m : x = 0
  · rw [m,map_zero,map_zero]
  have t : (K ∙ x) = ⊤ := Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) (by rw [finrank_span_singleton m]; omega))
  obtain ⟨a,u⟩ := mem_span_singleton.mp (show g x ∈ (K ∙ x) by rw [t]; trivial)
  obtain ⟨b,w⟩ := mem_span_singleton.mp (show h x ∈ (K ∙ x) by rw [t]; trivial)
  rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,←u,←w,map_smul,map_smul,←u,←w,smul_comm]

theorem linear_image (e : T ≃* Projectivization (⊤ : Subgroup (V ≃ₗ[K] V)))
    (d : 2 < finrank K V ∨ 3 < Nat.card K) : SLImage T := by
  have t : SLImage (Projectivization (⊤ : Subgroup (V ≃ₗ[K] V))) := by
    obtain ⟨f,u⟩ := special_range K V
    unfold Projectivization Derived
    rw [special_derived_of d,←u]
    exact ⟨K,inferInstance,inferInstance,_,(QuotientGroup.mk' _).comp f.rangeRestrict,
      (QuotientGroup.mk'_surjective _).comp f.rangeRestrict_surjective⟩
  obtain ⟨F,_,_,n,g,k⟩ := t
  exact ⟨F,inferInstance,inferInstance,n,e.symm.toMonoidHom.comp g,e.symm.surjective.comp k⟩

theorem plane [IsSimpleGroup T] (e : T ≃* Projectivization J) (a : Classical K V J)
    (m : finrank K V = 2) (na : Diagonal.Nonabelian T) : SLImage T := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank K V)
  rcases a.presentation with r|⟨D,r⟩
  · subst J
    exact linear_image e (Or.inr (RankOne.linear_size m e na))
  subst J
  by_cases t : SplitCase D
  · obtain ⟨C⟩ := full_chart t 1 (by omega)
    exact RankOne.plane m t (RankOne.polar_size (SmallRank.planePair C 0) m e na) e
  unfold SplitCase Hyperbolic.Twisted at t
  push_neg at t
  exact (BinaryForm.orthogonal m t.1 t.2 e na).elim

theorem outside_linear [IsSimpleGroup T] (e : T ≃* Projectivization J)
    (a : Classical K V J) (na : Diagonal.Nonabelian T) (n : ¬ SLImage T) :
    ∃ O : Model K V, J = fullGroup O ∧
      ((finrank K V = 3 ∧ Hyperbolic.Twisted O.s) ∨
        (finrank K V = 4 ∧ SplitCase O) ∨ 5 ≤ finrank K V) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  have l := minimum e na
  letI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank K V)
  have m : finrank K V ≠ 2 := fun h => n (plane e a h na)
  rcases a.presentation with r|⟨D,r⟩
  · subst J
    exact (n (linear_image e (Or.inl (by omega)))).elim
  subst J
  refine ⟨D,rfl,?_⟩
  by_cases d : finrank K V = 3
  · refine Or.inl ⟨d,?_⟩
    by_contra t
    have f : ∀ z, D.s.σ z = z := fun z => Classical.byContradiction (fun b => t ⟨z,b⟩)
    exact n (Conic.line d f e)
  right
  by_cases q : finrank K V = 4
  · refine Or.inl ⟨q,?_⟩
    by_contra k
    by_cases w : Nonempty (Chart D 2)
    · exact n (SplitFour.orthogonal w.some q (SplitFour.no_long (SmallRank.planePair w.some 0) k)
        e na)
    exact n (NormCircle.one_pair q w e)
  exact Or.inr (by omega)

theorem low [Finite T] [IsSimpleGroup T] (e : T ≃* Projectivization J)
    (a : Classical K V J) (h : finrank K V ≤ 6) (na : Diagonal.Nonabelian T) :
    SLImage T ∨ Threshold.Test T := by
  by_cases b : SLImage T
  · exact Or.inl b
  obtain ⟨D,rfl,w⟩ := outside_linear e a na b
  have l : 3 ≤ finrank K V := by rcases w with ⟨v,_⟩ | ⟨v,_⟩ | v <;> omega
  right
  rcases le_or_gt (Nat.card K) 4 with s|s
  · exact SmallRank.small_test na (tiny_field h e s)
  exact bounded (by omega) h s e na

end QIso.Supplement.LowPolar
