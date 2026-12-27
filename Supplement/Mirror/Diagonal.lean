import Supplement.Mirror.Motions

/-!
# Diagonal actions and their monomial conjugates

All matrices are compared on the two endpoints and on a
spanning family of residual eigenvectors.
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

theorem inverse (e : g x = y) : g⁻¹ y = x := e ▸ (show g⁻¹ (g x) = x from g.symm_apply_apply x)

theorem cancel (e : g x = y) : (g*h*g⁻¹) y = g (h x) := by
  rw [LinearEquiv.mul_apply,inverse e,LinearEquiv.mul_apply]

theorem powers (p : g x = a • x) (k : ℕ) : (g^k) x = (a^k) • x := by
  induction k with
  | zero => rw [pow_zero,pow_zero,one_smul]; rfl
  | succ k ih =>
    rw [pow_succ',pow_succ',LinearEquiv.mul_apply,ih,map_smul,p,smul_smul,mul_comm (a^k)]

theorem conjugate (p : g x = a • x) (r : h x = b • y) (m : b ≠ 0) :
    (h*g*h⁻¹) y = a • y := by
  have e := cancel (h := g) r
  rw [map_smul,p,map_smul,r,smul_comm a b y] at e
  exact smul_right_injective _ m e

variable {n : ℕ} {z : Fin n → P.part.rest}

structure Diagonal (P : Pair O) (z : Fin n → P.part.rest) (g : V ≃ₗ[K] V) : Prop where
  first : g P.u = P.u
  second : g P.v = P.v
  axis : ∀ i, ∃ a : K, g (z i).val = a • (z i).val

theorem Diagonal.commutes [NeZero n] (r : Diagonal P z h)
    (s : Diagonal P z g) (p : Axes P.residual.B z a) (d : finrank K P.part.rest = n) :
    Commute h g := by
  apply p.ext d
  · rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,r.first,s.first,r.first]
  · rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,r.second,s.second,r.second]
  intro i
  obtain ⟨a,u⟩ := r.axis i
  obtain ⟨b,v⟩ := s.axis i
  rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,u,v,map_smul,map_smul,u,v,smul_comm]

theorem Diagonal.conj (r : Diagonal P z h) (q : Across P j)
    (y : ∀ i, ∃ k, ∃ a : K, a ≠ 0 ∧ j (z k).val = a • (z i).val) :
    Diagonal P z (j*h*j⁻¹) := by
  obtain ⟨_,a,b,v,w,c,d⟩ := q
  refine ⟨?_,?_,fun i => ?_⟩
  · have u := conjugate (show h P.v = (1 : K) • P.v by rw [r.second,one_smul]) d w
    rwa [one_smul] at u
  · have u := conjugate (show h P.u = (1 : K) • P.u by rw [r.first,one_smul]) c v
    rwa [one_smul] at u
  obtain ⟨k,a,l,e⟩ := y i
  obtain ⟨b,t⟩ := r.axis k
  exact ⟨b,conjugate t e l⟩

theorem Diagonal.power [NeZero n] [Fintype K] (r : Diagonal P z h)
    (p : Axes P.residual.B z a) (d : finrank K P.part.rest = n) :
    h ^ (Fintype.card K ^ 2) = h := by
  have t {x : V} {a : K} (k : h x = a • x) :
      (h ^ (Fintype.card K ^ 2)) x = h x := by
    rw [powers k,FiniteField.pow_card_pow,k]
  apply p.ext d
  · exact t (a := 1) (by rw [r.first,one_smul])
  · exact t (a := 1) (by rw [r.second,one_smul])
  intro i
  obtain ⟨a,k⟩ := r.axis i
  exact t k

end QIso.Supplement.Mirror
