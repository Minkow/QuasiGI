import Supplement.ClassicalPresentation
import Supplement.ProjectiveLines
import Supplement.Simplicity.Transport

/-!
# The common fixed points of a one-vector stabilizer

Choose a new vector with the same norm, quadratic value and pairing
against the prescribed line. Transport by translations moves the
second vector to it. The linear case uses two shears.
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

theorem separated [Finite V] [Finite K] (O : Model K V) (high : 7 ≤ finrank K V) :
    Separates (⁅fullGroup O,fullGroup O⁆ : Subgroup _) := by
  intro x _ y ne
  let U := plane K x y
  have uy : y ∈ U := Submodule.mem_sup_right (mem_span_singleton_self y)
  obtain ⟨w,n,b,q,t⟩ := realize_in O U
    (by have : finrank K U ≤ 2 := plane_size K _ _; omega) y (O.B.right y)
  obtain ⟨g,m,a,h⟩ := Simplicity.independent high
    (Simplicity.room O (by have := size_line K x; omega)) ne n
    (fun w v => t _ (Submodule.mem_sup_left v)) b q
  exact ⟨g,Simplicity.contained O m,a _ (mem_span_singleton_self _),
    fun e => n ((h.symm.trans e).symm ▸ uy)⟩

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
