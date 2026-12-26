import Supplement.SplitFour.Product

/-!
# Transitivity on ordered hyperbolic pairs

The linear block supplies all scales of the first endpoint.
Moving the second vector must leave that endpoint unchanged,
including when a long-root correction is needed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SplitFour
open Module Submodule Subgroup Isometry PolarPair SmallRank
open _root_.Matrix (SpecialLinearGroup)
open Polar hiding step
open Recognition Trim LowPolar
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {H : Subgroup (V ≃ₗ[K] V)}
  {x y z : V} {g : V ≃ₗ[K] V} {T : Type v} [Group T]
open FixedPair
variable (C : Chart O 2)
local notation "S" => SpecialLinearGroup (Fin 2) K

theorem target (a : FullAt H O x) (sub : H ≤ fullGroup O)
    (m : g ∈ H) (p : O.B x (g z) ≠ 0)
    (r : ∀ t : K, t ≠ 0 → ∃ f ∈ H, f z = t • z)
    (s : Singular O y) (u : Singular O z) (n : O.B x y ≠ 0) :
    ∃ f ∈ H, f z = y := by
  let t := O.B x (g z) / O.B x y
  have k : t ≠ 0 := div_ne_zero p n
  obtain ⟨l,b,h⟩ := r t⁻¹ (inv_ne_zero k)
  obtain ⟨j,e,w⟩ := a.move sub (u.image (sub m)) (s.scale t) p
    (by rw [O.B.scale,show t = _ from rfl,div_mul_cancel₀ _ n])
  refine ⟨j*(g*l),H.mul_mem e (H.mul_mem m b),?_⟩
  rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,h,map_smul,map_smul,w,inv_smul_smul₀ k]

theorem transitive (P : Pair O) (sub : H ≤ fullGroup O) (a : FullAt H O P.u)
    (m : g ∈ H) (h : g P.u = P.v)
    (r : ∀ t : K, t ≠ 0 → ∃ f ∈ H, f P.u = t • P.u)
    (s : Singular O y) (n : y ≠ 0) : ∃ f ∈ H, f P.u = y := by
  have b := a.conj m (sub m)
  rw [h] at b
  have w : O.B P.v P.u ≠ 0 := by rw [P.vu]; exact one_ne_zero
  have v : O.B P.u P.v ≠ 0 := fun d => w (O.B.flip_zero d)
  have l (z : V) (j : Singular O z) (c : O.B P.v z ≠ 0) : ∃ f ∈ H, f P.u = z :=
    target b sub H.one_mem w r j a.sing c
  by_cases t : O.B P.v y = 0
  · by_cases d : O.B P.u y = 0
    · obtain ⟨k,q,u⟩ := a.escape v n d t
      obtain ⟨f,j,e⟩ := l _ (s.image (sub q)) u
      exact ⟨k⁻¹*f,H.mul_mem (H.inv_mem q) j,k.symm_apply_eq.mpr e⟩
    exact target a sub m (by rwa [h]) r s a.sing d
  exact l y s t

theorem arrange (P : Pair O) (sub : H ≤ fullGroup O) (a : FullAt H O P.u)
    (m : g ∈ H) (h : g P.u = P.v)
    (r : ∀ t : K, t ≠ 0 → ∃ f ∈ H, f P.u = t • P.u)
    (b : V ≃ₗ[K] V) (i : b ∈ fullGroup O) :
    ∃ f ∈ H, f P.u = b P.u ∧ f P.v = b P.v := by
  obtain ⟨j,t,e⟩ := transitive P sub a m h r (a.sing.image i) (b.map_ne_zero_iff.mpr a.nz)
  have s : Singular O P.v := ⟨P.vv,P.qv⟩
  have l : O.B P.u P.v ≠ 0 := by
    rw [P.uv]
    exact neg_ne_zero.mpr (eta_ne O)
  have u := a.conj t (sub t)
  obtain ⟨f,k,c,d⟩ := u.carry sub (s.image (sub t)) (s.image i)
    (by rw [(sub t).1]; exact l) (by rw [(sub t).1,e,i.1])
  exact ⟨f*j,H.mul_mem k t,c.trans e,d⟩

theorem pairs [Finite K] (dim : finrank K V = 4) (n : NoLong O)
    (b : V ≃ₗ[K] V) (i : b ∈ fullGroup O) : ∃ f ∈ (product C n).range,
      f (E C 0) = b (E C 0) ∧ f (F C 0) = b (F C 0) := by
  have l := first_in C n
  obtain ⟨g,m,h⟩ := (edges C n).opposite (by decide : (1 : Fin 2) ≠ 0) l
  have q : Seed O 0 := ⟨admissible_zero _,fun t u => ⟨0,0,0,by simp [n _ u]⟩⟩
  have a := FixedPair.endpoint C dim l
    (((edges C n).1 (by decide : (0 : Fin 2) ≠ 1)).grows _ (EE _ _ _))
    ⟨0,q,_,(product C n).range.one_mem,zero_long _ _⟩
  apply arrange (planePair C 0) (in_full C n) a m h _ b i
  intro t u
  obtain ⟨f,k,_,r⟩ := l.scale_E le_rfl 0 t u
  exact ⟨f,k,r⟩

end QIso.Supplement.SplitFour
