import Supplement.PolarPair.Maximal
import Supplement.PolarPair.Span
import Supplement.PolarPair.Bundle

/-!
# Nonzero coefficients in the anisotropic part

If the coefficient on the pivot vanished, the image of the
opposite singular vector would force the parameter to be singular.
In the two-dimensional case adjust a spanning pair to make its
pairing nonzero. This uses nondegeneracy even in characteristic two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Submodule Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}
open Trim
variable {n : ℕ} {C : Chart O n} {i j : Fin n}

theorem tail_coefficient (a : Anisotropic C) {b : C.W} (nz : b ≠ 0)
    (s : Singular O y) (d : O.B x y ≠ 0) (p : O.B y (tail C b) = 0)
    (r : Slide O x (tail C b) t g) (h : g ∈ Recognition.Derived O) : t ≠ 0 := by
  rintro rfl
  have l := s.image (inside O h)
  rw [r.short,step,O.B.flip_zero p,mul_zero,zero_smul,add_zero] at l
  have e := l.add (s.scale (-1)) (by
    rw [O.B.scale,O.B.add_left,O.B.scale_left,s.1,O.B.flip_zero p]; ring)
  rw [neg_one_smul,add_comm y,add_assoc,add_neg_cancel,add_zero] at e
  have v := e.scale (O.B x y)⁻¹
  rw [inv_smul_smul₀ d] at v
  exact nz (a.off_tail _ v)

theorem two_parameters (C : Chart O n) (few : finrank K C.W ≤ 2) :
    ∃ b : Fin 2 → C.W, (∀ U : Submodule K V, (∀ i, tail C (b i) ∈ U) →
      ∀ u, tail C u ∈ U) ∧ (0 < finrank K C.W → ∀ i, b i ≠ 0) := by
  obtain ⟨b,k⟩ := padding C few
  by_cases e : 0 < finrank K C.W
  · letI : FiniteDimensional K C.W := Module.Finite.of_finite
    haveI := finrank_pos_iff.mp e
    obtain ⟨w,nw⟩ := exists_ne (0 : C.W)
    refine ⟨fun i => if b i = 0 then w else b i,?_,?_⟩
    · intro U p
      apply k U
      intro i
      by_cases u : b i = 0
      · rw [u,map_zero]
        exact U.zero_mem
      simpa only [if_neg u] using p i
    intro _ i
    dsimp only
    split
    · exact nw
    assumption
  exact ⟨b,k,fun h => (e h).elim⟩

theorem paired_parameters (C : Chart O n) (few : finrank K C.W ≤ 2)
    (pos : 0 < finrank K C.W) (a : Anisotropic C) :
    ∃ b c : C.W, O.B (tail C b) (tail C c) ≠ 0 ∧
      ∀ U : Submodule K V, tail C b ∈ U → tail C c ∈ U → ∀ u, tail C u ∈ U := by
  obtain ⟨t,k,nz⟩ := two_parameters C few
  let x := t 0
  let y := t 1
  have full (U : Submodule K V) (m : tail C x ∈ U) (l : tail C y ∈ U) :
      ∀ u, tail C u ∈ U := by
    apply k U
    intro i
    fin_cases i
    · exact m
    exact l
  by_cases z : O.B (tail C x) (tail C y) = 0
  · have r : O.B (tail C x) (tail C x) ≠ 0 := by
      intro h
      let U := LinearMap.ker (O.B.right (tail C x))
      have e (v : V) : v ∈ U := all_mem C (fun i => O.B.flip_zero (E_tail C i x))
        (fun i => O.B.flip_zero (F_tail C i x)) (full U h z) v
      have l : tail C x = 0 := O.B.reg _ e
      exact nz pos 0 (a.off_tail x (by rw [l]; exact origin O))
    refine ⟨x,y+x,by rw [map_add,O.B.add,z,zero_add]; exact r,?_⟩
    intro U m l
    rw [map_add] at l
    exact full U m ((U.add_mem_iff_left m).mp l)
  exact ⟨x,y,z,full⟩

end QIso.Supplement.PolarPair
