import Supplement.Mirror.Diagonal

/-!
# A pair of reciprocal eigenvalues in the derived group
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Mirror
open Module Submodule Isometry PolarPair Recognition
open Polar hiding step
open FullDegree
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O} {x y w u v' : V} {t d c a b : K}
  {H : Subgroup (V ≃ₗ[K] V)} {g h f j : V ≃ₗ[K] V}

theorem comm_apply (h g : V ≃ₗ[K] V) (x : V) : ⁅h,g⁆ (g (h x)) = h (g x) := by
  rw [commutatorElement_def,LinearEquiv.mul_apply,inverse (g := g) (x := h x) rfl,
    LinearEquiv.mul_apply,inverse (g := h) (x := x) rfl,LinearEquiv.mul_apply]

variable [Finite V] {n : ℕ} {z : Fin n → P.part.rest} {i l : Fin n}

theorem Axes.weights (p : Axes P.residual.B z a) (q : Determined O)
    (e : i ≠ l) (n : b ≠ 1) (k : O.s.σ b * b = 1) :
    ∃ h ∈ Recognition.Derived O, Diagonal P z h ∧
      h (z i).val = b • (z i).val ∧ h (z l).val = b⁻¹ • (z l).val := by
  obtain ⟨g,r,u,v,x,y,f⟩ := p.swap q e
  obtain ⟨h,m,s,t⟩ := scale q (show O.B (z i).val (z i).val ≠ 0 by
    rw [p.length]; exact p.nz) n k
  have a := t _ (O.B.flip_zero (left P (z i)))
  have b' := t _ (O.B.flip_zero (right P (z i)))
  have c := t _ (p.zero e)
  have fix {w : V} (i : g w = w) (l : h w = w) : ⁅h,g⁆ w = w := by
    have o := comm_apply h g w
    rwa [l,i,l] at o
  have d := comm_apply h g (z l).val
  rw [c,y,s] at d
  have o := comm_apply h g (z i).val
  rw [s,map_smul,x,map_smul,c] at o
  have j : ⁅h,g⁆ (z l).val = b⁻¹ • (z l).val := by
    have r := congrArg (fun y : V => b⁻¹ • y) o
    simpa only [inv_smul_smul₀ (right_ne_zero_of_mul_eq_one k)] using r
  refine ⟨⁅h,g⁆,Subgroup.commutator_mem_commutator m r,⟨fix u a,fix v b',?_⟩,d,j⟩
  intro w
  by_cases i' : w = i
  · subst w
    exact ⟨_,d⟩
  by_cases l' : w = l
  · subst w
    exact ⟨_,j⟩
  exact ⟨1,by rw [one_smul]; exact fix (f w i' l') (t _ (p.zero (Ne.symm i')))⟩

end QIso.Supplement.Mirror
