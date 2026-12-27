import Supplement.BinaryFour.Symmetric
import Quasigroup.LeastAction
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/-!
# The simple image of a binary symplectic four-space

Pass from the permutation group to its derived subgroup using
the ambient subgroup map. Every nontrivial quotient of this
alternating group is isomorphic to it.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.BinaryFour
open Module Submodule Polar Isometry FullDegree Recognition
open Equiv
universe v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {D : Model K V} {x y z : V}

open Subgroup
variable {T : Type w} [Group T] [Nontrivial T]

theorem derived {A : Type v} [Group A] (H : Subgroup A)
    (e : H ≃* Perm (Fin 6)) :
    Nonempty (↥(⁅H,H⁆ : Subgroup A) ≃* Factors.Alt 6) := by
  have t : (commutator H).map H.subtype = ⁅H,H⁆ := map_subtype_commutator H
  have l : (commutator H).map e.toMonoidHom = alternatingGroup (Fin 6) := by
    unfold _root_.commutator
    rw [Subgroup.map_commutator,Subgroup.map_top_of_surjective _ e.surjective]
    exact alternatingGroup.commutator_perm_eq (by rw [Fintype.card_fin]; decide)
  let f := (commutator H).equivMapOfInjective H.subtype H.subtype_injective
  let g := (commutator H).equivMapOfInjective e.toMonoidHom e.injective
  exact ⟨(f.trans (MulEquiv.subgroupCongr t)).symm.trans
    (g.trans (MulEquiv.subgroupCongr l))⟩

theorem alternating [Finite V] [Finite K] (d : finrank K V = 4) (q : Nat.card K = 2)
    (s : LowPolar.SplitCase O) (e : T ≃* Projectivization (fullGroup O)) :
    Factors.Alternating T 6 := by
  obtain ⟨u⟩ := symmetric O d q s
  obtain ⟨f⟩ := derived _ u
  let π := QuotientGroup.mk' (center (Recognition.Derived O))
  let b := e.symm.toMonoidHom.comp (π.comp f.symm.toMonoidHom)
  have j : Function.Surjective b :=
    e.symm.surjective.comp ((QuotientGroup.mk'_surjective _).comp f.symm.surjective)
  letI := Factors.alt_simple (α := Fin 6) (by rw [Fintype.card_fin]; decide)
  have k : Function.Injective b := by
    apply (Factors.simple_dichotomy b).resolve_right
    intro t
    obtain ⟨a,n⟩ := exists_ne (1 : T)
    obtain ⟨x,rfl⟩ := j a
    exact n (t x)
  exact ⟨by decide,⟨(MulEquiv.ofBijective b ⟨k,j⟩).symm⟩⟩

end QIso.Supplement.BinaryFour
