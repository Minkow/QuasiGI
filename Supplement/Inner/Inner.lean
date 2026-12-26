import Supplement.Inner.Coefficients

/-!
# Innerness over a finite central simple algebra

For a multiplicative linear map, expansion along the left
multipliers supplies an intertwiner on the right. Its left
annihilator is a proper two-sided ideal.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Matrix
open Module
universe v w
variable {K : Type w} [Field K] {R : Type v} [Ring R] [Algebra K R]

variable [Finite R] [Nontrivial R]

theorem intertwiner (s : Simple R) (z : Central K R) (f : End K R)
    (one : f 1 = 1) (mul : ∀ x y : R, f (x*y) = f x * f y) :
    ∃ t : R, t ≠ 0 ∧ ∀ x, x*t = t*f x := by
  letI : FiniteDimensional K R := Module.Finite.of_finite
  let a := finBasis K R
  have b := expansion_bijective s z a
  obtain ⟨c,h⟩ := b.surjective f
  have nz : ∃ i, c i ≠ 0 := by
    by_contra! n
    have e : c = 0 := funext n
    rw [e,map_zero] at h
    exact zero_ne_one ((DFunLike.congr_fun h 1).trans one)
  obtain ⟨i,d⟩ := nz
  refine ⟨c i,d,fun x => ?_⟩
  have e : (fun j => x*c j) = fun j => c j*f x := by
    apply b.injective
    apply LinearMap.ext
    intro y
    have p := mul y x
    rw [←h]
    rw [←h,expansion_eval,expansion_eval,Finset.sum_mul] at p
    simp only [expansion_eval,mul_assoc] at p ⊢
    exact p
  exact congrFun e i

omit [Algebra K R] [Nontrivial R] in
theorem Simple.unit_of_intertwiner (s : Simple R) {t : R} (n : t ≠ 0)
    (f : R → R) (h : ∀ x, x*t = t*f x) : IsUnit t := by
  let I := LinearMap.ker (LinearMap.toSpanSingleton R R t)
  have k : I = ⊥ := by
    apply (s I ?_).resolve_right
    · intro z
      have w : (1 : R) ∈ I := z.symm ▸ Submodule.mem_top
      apply n
      exact (one_mul t).symm.trans w
    intro x a y
    change x*t = 0 at a
    change x*y*t = 0
    rw [mul_assoc,h,←mul_assoc,a,zero_mul]
  have inj := LinearMap.ker_eq_bot.mp k
  obtain ⟨u,e⟩ := (Finite.surjective_of_injective inj) (1 : R)
  change u*t = 1 at e
  have l : t*u = 1 := by
    apply inj
    change t*u*t = 1*t
    rw [mul_assoc,e,mul_one,one_mul]
  exact ⟨⟨t,u,l,e⟩,rfl⟩

theorem inner (s : Simple R) (z : Central K R) (f : End K R)
    (one : f 1 = 1) (mul : ∀ x y : R, f (x*y) = f x * f y) :
    ∃ u : Rˣ, ∀ x, x * (u : R) = (u : R) * f x := by
  obtain ⟨t,n,h⟩ := intertwiner s z f one mul
  exact ⟨(s.unit_of_intertwiner n f h).unit,h⟩

end QIso.Supplement.Matrix
