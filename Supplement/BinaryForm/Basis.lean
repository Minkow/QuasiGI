import Supplement.BinaryForm.Derived
import Supplement.Recognition.Displacement
import Quasigroup.WittDiagonal

/-!
# Coordinates for a nonzero binary norm

The first vector has nonzero norm. The second can be chosen
independently with nonzero pairing. For an unmarked model the
plain-form axiom rules out a zero cross coefficient.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.BinaryForm
open Subgroup Module
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]

open Polar Submodule
variable {O : Model K V} {x y : V}

theorem choose_second [Finite V] (dim : finrank K V = 2) (nx : x ≠ 0) (O : Model K V) :
    ∃ y, y ∉ (K ∙ x) ∧ O.B x y ≠ 0 := by
  obtain ⟨z,nz⟩ := Recognition.outside (U := K ∙ x) (by rw [dim,finrank_span_singleton nx]; decide)
  by_cases a : O.B x z ≠ 0
  · exact ⟨_,nz,a⟩
  obtain ⟨w,r⟩ := O.unit nx
  have k : O.B x w ≠ 0 := fun e => one_ne_zero (r.symm.trans (O.B.flip_zero e))
  by_cases l : w ∈ (K ∙ x)
  · refine ⟨z+w,fun e => nz ?_,by rw [O.B.add,not_ne_iff.mp a,zero_add]; exact k⟩
    simpa only [add_sub_cancel_right] using (K ∙ x).sub_mem e l
  exact ⟨_,l,k⟩

theorem basis [Finite V] (dim : finrank K V = 2) (nx : x ≠ 0) (ny : y ∉ (K ∙ x)) :
    ∃ C : (K × K) ≃ₗ[K] V, ∀ a b : K, C (a,b) = a • x + b • y := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  let f : K × K →ₗ[K] V := (LinearMap.toSpanSingleton K V x).coprod
    (LinearMap.toSpanSingleton K V y)
  have u : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    rintro ⟨a,b⟩ t
    change a • x + b • y = 0 at t
    by_cases h : b = 0
    · rw [h,zero_smul,add_zero] at t
      exact Prod.ext ((smul_eq_zero.mp t).resolve_right nx) h
    exfalso
    apply ny
    have v : b • y ∈ (K ∙ x) := by
      rw [eq_neg_of_add_eq_zero_right t]
      exact (K ∙ x).neg_mem ((K ∙ x).smul_mem _ (mem_span_singleton_self _))
    simpa only [inv_smul_smul₀ h] using (K ∙ x).smul_mem b⁻¹ v
  have b := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show finrank K (K × K) = finrank K V by rw [dim,finrank_prod,finrank_self])).mp u
  exact ⟨LinearEquiv.ofBijective f ⟨u,b⟩,fun _ _ => rfl⟩

theorem polarization (h : ∀ a, O.s.σ a = a) (nx : O.N x ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ ∀ v w, O.N (v+w) = O.N v + O.N w + t * O.B v w := by
  have a : O.s.η = -1 := by
    have u := O.eigen x
    rw [h] at u
    exact neg_eq_iff_eq_neg.mp (mul_right_cancel₀ nx (u.trans (one_mul _).symm))
  cases t : O.marked with
  | true =>
    exact ⟨1,one_ne_zero,fun v w => by simp only [Model.N,t,if_true,(O.extra t).2.2,one_mul]⟩
  | false =>
    have two : (2 : K) ≠ 0 := by
      obtain ⟨w,b⟩ := (O.plain t).2 x
      have z : O.s.star w = -w := by change O.s.η*O.s.σ w = _; rw [a,h,neg_one_mul]
      rw [z] at b
      intro e
      apply nx
      rw [Model.N,t,if_neg (by decide)]
      linear_combination b - w*e
    refine ⟨2,two,fun v w => ?_⟩
    simp only [Model.N,t,Bool.false_eq_true,if_false]
    rw [O.B.add_left,O.B.add,O.B.add,O.swap v w]
    change O.B v v + O.B v w + (-(O.s.η * O.s.σ (O.B v w)) + O.B w w) = _
    rw [a,h]
    ring

theorem cross (h : ∀ a, O.s.σ a = a) (nx : O.N x ≠ 0) (l : O.B x y ≠ 0) :
    ∃ b : K, b ≠ 0 ∧ ∀ r s : K, O.N (r • x + s • y) =
      r*r*O.N x + r*s*b + s*s*O.N y := by
  obtain ⟨t,n,p⟩ := polarization h nx
  refine ⟨_,mul_ne_zero n l,fun r s => ?_⟩
  rw [p,O.homogeneous,O.homogeneous,O.B.scale_left,O.twist,O.B.scale,h,h]
  ring

theorem of_norm (h : ∀ a, O.s.σ a = a) (nx : O.N x ≠ 0)
    {g : V ≃ₗ[K] V} (m : ∀ v, O.N (g v) = O.N v) : g ∈ fullGroup O := by
  obtain ⟨t,n,p⟩ := polarization h nx
  refine ⟨fun v w => ?_,fun v => ?_⟩
  · have e := m (v+w)
    rw [map_add,p,p,m,m] at e
    exact mul_left_cancel₀ n (add_left_cancel e)
  cases f : O.marked with
  | true => simpa only [Model.N,f,if_true] using m v
  | false => rw [(O.plain f).1]; rfl

end QIso.Supplement.BinaryForm
