import Supplement.Split.Parameter
import Supplement.Bruhat.Block

/-!
# The subgroup fixing the root labels and centralizing all scales

This definition does not require a normalizer theorem. The simple
diagonals belong to the subgroup, and a simple reflection conjugates
it into itself.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

namespace LocalData
variable (D : LocalData P K G)

def torus : Subgroup G where
  carrier := {g | (∀ x, P.Root x → move g (D.A x) = D.A x) ∧
    ∀ i (a : Kˣ), MulAut.conj g ((D.R i).scale a) = (D.R i).scale a}
  one_mem' := ⟨fun _ _ => move_one _,fun _ _ => by rw [map_one]; rfl⟩
  mul_mem' := by
    rintro g h ⟨f,j⟩ ⟨k,r⟩
    exact ⟨fun x e => by rw [move_mul,k x e,f x e],fun i a => by
      rw [map_mul,MulAut.mul_apply,r i a,j i a]⟩
  inv_mem' := by
    rintro g ⟨h,k⟩
    constructor
    · intro x e
      have m := move_inv g (D.A x)
      rwa [h x e] at m
    intro i a
    have m : MulAut.conj g⁻¹ (MulAut.conj g ((D.R i).scale a)) = (D.R i).scale a := by
      rw [←MulAut.mul_apply,←map_mul,inv_mul_cancel,map_one]; rfl
    rwa [k i a] at m

theorem torus_mem {g : G} : g ∈ D.torus ↔ (∀ x, P.Root x → move g (D.A x) = D.A x) ∧
    ∀ i (a : Kˣ), MulAut.conj g ((D.R i).scale a) = (D.R i).scale a := Iff.rfl

variable [Fintype I] [Finite K] {D} (C : D.roots.Cartan)
include C

theorem scale_mem (i : I) (a : Kˣ) : (D.R i).scale a ∈ D.torus :=
  ⟨fun _ h => normalize C (Acts.basic C i a) h,fun j b => C.central j i a b⟩

theorem turn_mem (i : I) {g : G} (h : g ∈ D.torus) : (D.R i).s⁻¹*g*(D.R i).s ∈ D.torus := by
  obtain ⟨f,k⟩ := D.torus_mem.mp h
  constructor
  · intro x r
    rw [move_mul,move_mul,D.motion i _ r,f _ (P.reflect_root i r),←D.motion i _ r,move_inv]
  intro j a
  have p : MulAut.conj (D.R i).s ((D.R j).scale a) =
      (D.R i).scale (a ^ (P.B (simple i) (simple j)))⁻¹ * (D.R j).scale a :=
    (C.action i j a).through
  rw [map_mul,map_mul,MulAut.mul_apply,MulAut.mul_apply,p,map_mul,k,k,←p,
    ←MulAut.mul_apply,←map_mul,inv_mul_cancel,map_one]
  rfl

end LocalData

end QIso.Supplement.SimplyLaced
