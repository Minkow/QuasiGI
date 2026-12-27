import Supplement.ClassicalPresentation
import Supplement.ProjectiveLines
import Supplement.Simplicity.Transport
import Supplement.RankTwo.Coefficients

/-!
# The common fixed points of a one-vector stabilizer

Choose a singular direction perpendicular to the first vector and
visible to the second. A slide at this direction moves the second
vector, as seen by pairing against an auxiliary vector. For a split four-space a nonzero central translation suffices.
The linear case uses two shears.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Submodule Polar
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {J : Subgroup (V ≃ₗ[K] V)}

def Separates (T : Subgroup (V ≃ₗ[K] V)) : Prop :=
  ∀ x : V, x ≠ 0 → ∀ y ∉ (K ∙ x : Submodule K V), ∃ g ∈ T, g x = x ∧ g y ≠ y

namespace Isometry

theorem separated_range [Finite V] [Finite K] (O : Model K V) (hi : Recognition.PolarRange O) :
    Separates (⁅fullGroup O,fullGroup O⁆ : Subgroup _) := by
  intro x _ y ne
  obtain ⟨f,u,o⟩ := LinearMap.exists_extend_of_notMem (0 : (K ∙ x : Submodule K V) →ₗ[K] K) ne 1
  obtain ⟨z,s,h,b⟩ := Simplicity.seeing O _
    (hi.spare x) f
    (fun w m => DFunLike.congr_fun u ⟨w,m⟩) o
  by_cases high : 5 ≤ finrank K V
  case neg =>
    obtain ⟨P,_,_⟩ := hi.spare x
    obtain ⟨a,n,t⟩ := RankOne.direction P (hi.resolve_left high).2.1
    obtain ⟨g,d,r⟩ := Simplicity.long hi s t
    have nz : z ≠ 0 := fun e => one_ne_zero (b.symm.trans (by rw [e]; simp))
    refine ⟨g,d,?_,?_⟩
    · rw [r,h _ (mem_span_singleton_self _),mul_zero,zero_smul,add_zero]
    rw [r,b,mul_one,ne_eq,add_eq_left]
    exact smul_ne_zero n nz
  obtain ⟨w,l,v,m,k⟩ := Recognition.test_pair O (plane K x z)
    (by have := plane_size K x z; omega)
  have wz := l z (Submodule.mem_sup_right (mem_span_singleton_self _))
  have vz := m z (Submodule.mem_sup_right (mem_span_singleton_self _))
  have nz : O.B v w ≠ 0 := right_ne_zero_of_mul_eq_one k
  obtain ⟨g,d,t,r⟩ := PolarPair.residual_slide hi s (O.B.flip_zero wz)
  refine ⟨g,d,r.fixes (h _ (mem_span_singleton_self _))
    (l _ (Submodule.mem_sup_left (mem_span_singleton_self _))),fun e => nz ?_⟩
  have q : O.B v (g y) = O.B v y := congrArg (fun a => O.B v a) e
  rw [r,Recognition.step,b,one_smul,O.B.add,O.B.add,O.B.add,O.B.scale,O.B.scale,
    vz,mul_zero,mul_zero,add_zero,add_zero] at q
  exact add_left_cancel (q.trans (add_zero _).symm)

theorem separated [Finite V] [Finite K] (O : Model K V) (high : 5 ≤ finrank K V) :
    Separates (⁅fullGroup O,fullGroup O⁆ : Subgroup _) :=
  separated_range O (.inl high)

end Isometry

def shear (x : V) (f : Dual K V) (z : f x = 0) : V ≃ₗ[K] V where
  toFun y := y + f y • x
  invFun y := y - f y • x
  left_inv y := by simp [map_smul,z]
  right_inv y := by simp [map_smul,z]
  map_add' a b := by rw [map_add,add_smul]; abel
  map_smul' c y := by rw [map_smul,smul_add,smul_smul]; rfl

theorem linear_separated [Finite V] (high : 2 < finrank K V) :
    Separates (K := K) (V := V) (⁅(⊤ : Subgroup (V ≃ₗ[K] V)),⊤⁆ : Subgroup (V ≃ₗ[K] V)) := by
  intro x nx y ne
  let L : Submodule K V := K ∙ x
  let U := Isometry.plane K x y
  have ux : x ∈ U := Submodule.mem_sup_left (mem_span_singleton_self x)
  have uy : y ∈ U := Submodule.mem_sup_right (mem_span_singleton_self y)
  obtain ⟨z,nz⟩ : ∃ z, z ∉ U := by
    by_contra! h
    have top : U = ⊤ := top_unique (fun z _ => h z)
    have lo : finrank K U ≤ 2 := Isometry.plane_size K x y
    rw [top,finrank_top] at lo
    omega
  obtain ⟨f,u,fz⟩ := LinearMap.exists_extend_of_notMem (0 : U →ₗ[K] K) nz 1
  have fx : f x = 0 := DFunLike.congr_fun u ⟨x,ux⟩
  have fy : f y = 0 := DFunLike.congr_fun u ⟨y,uy⟩
  obtain ⟨l,lx,ly⟩ := LinearMap.exists_extend_of_notMem (0 : L →ₗ[K] K) ne 1
  obtain ⟨p,t,pz⟩ := LinearMap.exists_extend_of_notMem (l.comp U.subtype) nz 0
  have px : p x = 0 := (DFunLike.congr_fun t ⟨x,ux⟩).trans
    (DFunLike.congr_fun lx ⟨x,mem_span_singleton_self _⟩)
  have py : p y = 1 := (DFunLike.congr_fun t ⟨y,uy⟩).trans ly
  let a := shear x f fx
  let b := shear z p pz
  refine ⟨_,Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b),?_,?_⟩
  · rw [commutatorElement_def]
    change a (b (a.symm (b.symm x))) = x
    simp [a,b,shear,px,fx]
  rw [commutatorElement_def]
  change a (b (a.symm (b.symm y))) ≠ y
  have e : a (b (a.symm (b.symm y))) = y+x := by
    simp [a,b,shear,fx,fy,fz,px,py,pz]
    abel
  rw [e]
  simpa using nx

end QIso.Supplement
